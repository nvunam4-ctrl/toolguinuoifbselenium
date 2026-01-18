import os
import sys
import json
import random
import time
import math
import threading
import requests
import hashlib
import re
from datetime import datetime, timedelta
from collections import deque
from typing import Optional, List, Dict, Any, Callable
from dataclasses import dataclass, field
from enum import Enum
import traceback
from urllib.parse import urlparse

# Cài đặt: pip install selenium undetected-chromedriver rich customtkinter pillow requests

try:
    from rich.console import Console, Group
    from rich.panel import Panel
    from rich.table import Table
    from rich.progress import Progress, SpinnerColumn, BarColumn, TextColumn
    from rich.live import Live
    from rich.layout import Layout
    from rich.text import Text
    from rich import box
    from rich.align import Align
    from rich.columns import Columns
except ImportError:
    os.system('pip install rich')
    from rich.console import Console, Group
    from rich.panel import Panel
    from rich.table import Table
    from rich.progress import Progress, SpinnerColumn, BarColumn, TextColumn
    from rich.live import Live
    from rich.layout import Layout
    from rich.text import Text
    from rich import box
    from rich.align import Align
    from rich.columns import Columns

try:
    import undetected_chromedriver as uc
    from selenium.webdriver.common.by import By
    from selenium.webdriver.common.keys import Keys
    from selenium.webdriver.common.action_chains import ActionChains
    from selenium.webdriver.support.ui import WebDriverWait
    from selenium.webdriver.support import expected_conditions as EC
    from selenium.common.exceptions import (
        TimeoutException, NoSuchElementException, 
        StaleElementReferenceException, ElementClickInterceptedException,
        WebDriverException, ElementNotInteractableException
    )
except ImportError:
    os.system('pip install undetected-chromedriver selenium')
    import undetected_chromedriver as uc
    from selenium.webdriver.common.by import By
    from selenium.webdriver.common.keys import Keys
    from selenium.webdriver.common.action_chains import ActionChains
    from selenium.webdriver.support.ui import WebDriverWait
    from selenium.webdriver.support import expected_conditions as EC
    from selenium.common.exceptions import (
        TimeoutException, NoSuchElementException, 
        StaleElementReferenceException, ElementClickInterceptedException,
        WebDriverException, ElementNotInteractableException
    )

# CustomTkinter GUI
try:
    import customtkinter as ctk
    from tkinter import messagebox, filedialog
    from PIL import Image, ImageTk
except ImportError:
    os.system('pip install customtkinter pillow')
    import customtkinter as ctk
    from tkinter import messagebox, filedialog
    from PIL import Image, ImageTk

console = Console()

# ══════════════════════════════════════════════════════════════════════
#                         GLOBAL STATISTICS
# ══════════════════════════════════════════════════════════════════════

class Stats:
    def __init__(self):
        self.total_likes = 0
        self.total_comments = 0
        self.total_follows = 0
        self.total_friends = 0
        self.total_groups = 0
        self.total_reactions = 0
        self.total_shares = 0
        self.total_videos = 0
        self.total_stories = 0
        self.total_scrolls = 0
        self.total_clicks = 0
        self.total_errors = 0
        self.start_time = datetime.now()
        self.current_account = "Chưa đăng nhập"
        self.current_action = "Đang khởi tạo..."
        self.logs = deque(maxlen=10)
    
    def add_log(self, msg, status="info"):
        icons = {"success": "✅", "error": "❌", "info": "ℹ️", "warning": "⚠️"}
        colors = {"success": "green", "error": "red", "info": "cyan", "warning": "yellow"}
        timestamp = datetime.now().strftime("%H:%M:%S")
        self.logs.append((colors[status], f"{icons[status]} [{timestamp}] {msg}"))
    
    def get_runtime(self):
        delta = datetime.now() - self.start_time
        hours, remainder = divmod(int(delta.total_seconds()), 3600)
        minutes, seconds = divmod(remainder, 60)
        return f"{hours:02d}:{minutes:02d}:{seconds:02d}"

stats = Stats()
# Cờ điều khiển chạy/dừng an toàn cho thread
RUN_FLAG = {'running': False}
RUN_LOCK = threading.Lock()


# ══════════════════════════════════════════════════════════════════════
#                         TASK STATUS & ENUMS
# ══════════════════════════════════════════════════════════════════════

class TaskStatus(Enum):
    SUCCESS = "success"
    FAILED = "failed"
    SKIPPED = "skipped"
    NOT_AVAILABLE = "not_available"
    RATE_LIMITED = "rate_limited"
    BLOCKED = "blocked"


@dataclass
class TaskResult:
    status: TaskStatus
    message: str = ""
    retry_after: int = 0
    switch_task: bool = False
    data: Any = None


@dataclass 
class ProxyConfig:
    host: str
    port: int
    username: str = ""
    password: str = ""
    proxy_type: str = "http"  # http, https, socks4, socks5
    
    @property
    def url(self) -> str:
        auth = f"{self.username}:{self.password}@" if self.username else ""
        return f"{self.proxy_type}://{auth}{self.host}:{self.port}"
    
    @property
    def selenium_proxy(self) -> str:
        return f"{self.host}:{self.port}"
    
    def to_dict(self) -> dict:
        return {
            "host": self.host,
            "port": self.port,
            "username": self.username,
            "password": self.password,
            "proxy_type": self.proxy_type
        }
    
    @staticmethod
    def from_string(proxy_str: str) -> Optional['ProxyConfig']:
        """Parse proxy string: type://user:pass@host:port hoặc host:port:user:pass"""
        try:
            proxy_str = proxy_str.strip()
            if not proxy_str:
                return None
            
            # Format: type://user:pass@host:port
            if "://" in proxy_str:
                parsed = urlparse(proxy_str)
                return ProxyConfig(
                    host=parsed.hostname or "",
                    port=parsed.port or 80,
                    username=parsed.username or "",
                    password=parsed.password or "",
                    proxy_type=parsed.scheme or "http"
                )
            
            # Format: host:port:user:pass hoặc host:port
            parts = proxy_str.split(":")
            if len(parts) >= 2:
                return ProxyConfig(
                    host=parts[0],
                    port=int(parts[1]),
                    username=parts[2] if len(parts) > 2 else "",
                    password=parts[3] if len(parts) > 3 else "",
                    proxy_type="http"
                )
            return None
        except Exception:
            return None


# ══════════════════════════════════════════════════════════════════════
#                         PROXY MANAGER
# ══════════════════════════════════════════════════════════════════════

class ProxyManager:
    """Quản lý proxy với rotation, health check và failover"""
    
    def __init__(self):
        self.proxies: List[ProxyConfig] = []
        self.current_index = 0
        self.failed_proxies: Dict[str, datetime] = {}
        self.proxy_stats: Dict[str, Dict] = {}
        self.cooldown_time = 300  # 5 phút cooldown cho proxy fail
        self.lock = threading.Lock()
    
    def add_proxy(self, proxy: ProxyConfig):
        """Thêm proxy vào pool"""
        with self.lock:
            self.proxies.append(proxy)
            self.proxy_stats[proxy.url] = {
                "success": 0,
                "failed": 0,
                "last_used": None,
                "avg_response_time": 0
            }
    
    def add_proxies_from_text(self, text: str):
        """Thêm nhiều proxy từ text (mỗi dòng 1 proxy)"""
        for line in text.strip().splitlines():
            proxy = ProxyConfig.from_string(line)
            if proxy:
                self.add_proxy(proxy)
    
    def get_next_proxy(self) -> Optional[ProxyConfig]:
        """Lấy proxy tiếp theo (round-robin với health check)"""
        with self.lock:
            if not self.proxies:
                return None
            
            now = datetime.now()
            attempts = 0
            
            while attempts < len(self.proxies):
                proxy = self.proxies[self.current_index]
                self.current_index = (self.current_index + 1) % len(self.proxies)
                
                # Check cooldown
                if proxy.url in self.failed_proxies:
                    fail_time = self.failed_proxies[proxy.url]
                    if (now - fail_time).seconds < self.cooldown_time:
                        attempts += 1
                        continue
                    else:
                        del self.failed_proxies[proxy.url]
                
                return proxy
            
            # Tất cả proxy đều fail, reset và thử lại
            self.failed_proxies.clear()
            return self.proxies[0] if self.proxies else None
    
    def mark_success(self, proxy: ProxyConfig, response_time: float = 0):
        """Đánh dấu proxy hoạt động tốt"""
        with self.lock:
            if proxy.url in self.proxy_stats:
                stats = self.proxy_stats[proxy.url]
                stats["success"] += 1
                stats["last_used"] = datetime.now()
                if response_time > 0:
                    old_avg = stats["avg_response_time"]
                    stats["avg_response_time"] = (old_avg * 0.7) + (response_time * 0.3)
    
    def mark_failed(self, proxy: ProxyConfig):
        """Đánh dấu proxy fail"""
        with self.lock:
            if proxy.url in self.proxy_stats:
                self.proxy_stats[proxy.url]["failed"] += 1
            self.failed_proxies[proxy.url] = datetime.now()
    
    def check_proxy(self, proxy: ProxyConfig, timeout: int = 10) -> bool:
        """Kiểm tra proxy có hoạt động không"""
        try:
            proxies = {
                "http": proxy.url,
                "https": proxy.url
            }
            start = time.time()
            response = requests.get(
                "https://www.facebook.com",
                proxies=proxies,
                timeout=timeout,
                headers={"User-Agent": "Mozilla/5.0"}
            )
            elapsed = time.time() - start
            
            if response.status_code == 200:
                self.mark_success(proxy, elapsed)
                return True
            return False
        except Exception:
            self.mark_failed(proxy)
            return False
    
    def get_healthy_proxy(self) -> Optional[ProxyConfig]:
        """Lấy proxy đã được verify"""
        for _ in range(min(3, len(self.proxies))):
            proxy = self.get_next_proxy()
            if proxy and self.check_proxy(proxy):
                return proxy
        return self.get_next_proxy()  # Fallback
    
    def get_stats(self) -> Dict:
        """Lấy thống kê proxy"""
        with self.lock:
            return {
                "total": len(self.proxies),
                "active": len(self.proxies) - len(self.failed_proxies),
                "failed": len(self.failed_proxies),
                "stats": dict(self.proxy_stats)
            }


# ══════════════════════════════════════════════════════════════════════
#                         SMART TASK MANAGER
# ══════════════════════════════════════════════════════════════════════

class SmartTaskManager:
    """Quản lý task thông minh với adaptive scheduling và fallback"""
    
    def __init__(self):
        self.task_stats: Dict[str, Dict] = {}
        self.task_cooldowns: Dict[str, datetime] = {}
        self.consecutive_failures: Dict[str, int] = {}
        self.task_weights: Dict[str, float] = {}
        self.blocked_tasks: set = set()
        self.lock = threading.Lock()
        
        # Default weights
        self.default_weights = {
            "like": 1.0,
            "reaction": 0.8,
            "comment": 0.6,
            "follow": 0.5,
            "add_friend": 0.4,
            "join_group": 0.3,
            "watch_video": 0.7,
            "view_story": 0.6,
            "marketplace": 0.5,
            "random_browse": 1.0
        }
        
        # Task dependencies (nếu task này fail, có thể do FB không có content)
        self.task_fallbacks = {
            "view_story": ["watch_video", "random_browse", "like"],
            "watch_video": ["view_story", "random_browse", "like"],
            "comment": ["like", "reaction", "random_browse"],
            "reaction": ["like", "random_browse"],
            "add_friend": ["follow", "random_browse"],
            "follow": ["add_friend", "random_browse"],
            "join_group": ["random_browse", "like"],
            "marketplace": ["random_browse"],
            "like": ["random_browse"],
            "random_browse": []
        }
    
    def initialize_tasks(self, enabled_tasks: List[str]):
        """Khởi tạo task manager với danh sách task được bật"""
        with self.lock:
            for task in enabled_tasks:
                if task not in self.task_stats:
                    self.task_stats[task] = {
                        "success": 0,
                        "failed": 0,
                        "skipped": 0,
                        "not_available": 0,
                        "total_time": 0,
                        "last_success": None,
                        "last_attempt": None
                    }
                self.task_weights[task] = self.default_weights.get(task, 0.5)
                self.consecutive_failures[task] = 0
    
    def get_next_task(self, enabled_tasks: List[str], exclude: List[str] = None) -> Optional[str]:
        """Chọn task tiếp theo thông minh dựa trên weight và history"""
        with self.lock:
            exclude = exclude or []
            available_tasks = [
                t for t in enabled_tasks 
                if t not in exclude and t not in self.blocked_tasks
                and t not in self.task_cooldowns
            ]
            
            if not available_tasks:
                # Clear cooldowns nếu hết task
                expired = [
                    t for t, time in self.task_cooldowns.items()
                    if (datetime.now() - time).seconds > 60
                ]
                for t in expired:
                    del self.task_cooldowns[t]
                
                available_tasks = [
                    t for t in enabled_tasks
                    if t not in exclude and t not in self.blocked_tasks
                ]
            
            if not available_tasks:
                # Fallback: reset everything
                self.blocked_tasks.clear()
                self.task_cooldowns.clear()
                available_tasks = list(enabled_tasks)
            
            if not available_tasks:
                return None
            
            # Weighted random selection
            weights = [self.task_weights.get(t, 0.5) for t in available_tasks]
            total_weight = sum(weights)
            
            if total_weight == 0:
                return random.choice(available_tasks)
            
            # Normalize và random
            r = random.uniform(0, total_weight)
            cumulative = 0
            for task, weight in zip(available_tasks, weights):
                cumulative += weight
                if r <= cumulative:
                    return task
            
            return available_tasks[-1]
    
    def get_fallback_task(self, failed_task: str, enabled_tasks: List[str]) -> Optional[str]:
        """Lấy task thay thế khi task hiện tại fail"""
        fallbacks = self.task_fallbacks.get(failed_task, [])
        
        for fallback in fallbacks:
            if fallback in enabled_tasks and fallback not in self.blocked_tasks:
                return fallback
        
        # Random từ các task còn lại
        return self.get_next_task(enabled_tasks, exclude=[failed_task])
    
    def report_result(self, task: str, result: TaskResult):
        """Báo cáo kết quả task"""
        with self.lock:
            if task not in self.task_stats:
                self.task_stats[task] = {
                    "success": 0, "failed": 0, "skipped": 0, 
                    "not_available": 0, "total_time": 0,
                    "last_success": None, "last_attempt": None
                }
            
            stats = self.task_stats[task]
            stats["last_attempt"] = datetime.now()
            
            if result.status == TaskStatus.SUCCESS:
                stats["success"] += 1
                stats["last_success"] = datetime.now()
                self.consecutive_failures[task] = 0
                # Tăng weight nếu thành công
                self.task_weights[task] = min(1.5, self.task_weights.get(task, 0.5) * 1.1)
                
            elif result.status == TaskStatus.FAILED:
                stats["failed"] += 1
                self.consecutive_failures[task] = self.consecutive_failures.get(task, 0) + 1
                # Giảm weight nếu fail
                self.task_weights[task] = max(0.1, self.task_weights.get(task, 0.5) * 0.8)
                
                # Block task nếu fail liên tục
                if self.consecutive_failures[task] >= 3:
                    self.task_cooldowns[task] = datetime.now()
                    stats.add_log(f"Task {task} bị cooldown do fail liên tục", "warning")
                    
            elif result.status == TaskStatus.NOT_AVAILABLE:
                stats["not_available"] += 1
                # Cooldown ngắn cho task không có content
                self.task_cooldowns[task] = datetime.now()
                
            elif result.status == TaskStatus.RATE_LIMITED:
                stats["failed"] += 1
                # Cooldown dài cho rate limit
                self.task_cooldowns[task] = datetime.now()
                if result.retry_after > 0:
                    time.sleep(min(result.retry_after, 60))
                    
            elif result.status == TaskStatus.BLOCKED:
                stats["failed"] += 1
                self.blocked_tasks.add(task)
    
    def should_continue(self, task: str) -> bool:
        """Kiểm tra có nên tiếp tục task không"""
        with self.lock:
            if task in self.blocked_tasks:
                return False
            if self.consecutive_failures.get(task, 0) >= 5:
                return False
            return True
    
    def get_task_stats(self) -> Dict:
        """Lấy thống kê task"""
        with self.lock:
            return {
                "stats": dict(self.task_stats),
                "weights": dict(self.task_weights),
                "blocked": list(self.blocked_tasks),
                "cooldowns": list(self.task_cooldowns.keys())
            }
    
    def reset(self):
        """Reset tất cả"""
        with self.lock:
            self.task_cooldowns.clear()
            self.blocked_tasks.clear()
            for task in self.consecutive_failures:
                self.consecutive_failures[task] = 0


# Global managers
proxy_manager = ProxyManager()
task_manager = SmartTaskManager()


# ══════════════════════════════════════════════════════════════════════
#                         BANNER & UI
# ══════════════════════════════════════════════════════════════════════

def show_banner():
    os.system('cls' if os.name == 'nt' else 'clear')
    
    banner = """
[bold cyan]
 ███████╗██████╗     ██████╗ ██████╗  ██████╗     ███╗   ███╗ █████╗ ██╗  ██╗
 ██╔════╝██╔══██╗    ██╔══██╗██╔══██╗██╔═══██╗    ████╗ ████║██╔══██╗╚██╗██╔╝
 █████╗  ██████╔╝    ██████╔╝██████╔╝██║   ██║    ██╔████╔██║███████║ ╚███╔╝ 
 ██╔══╝  ██╔══██╗    ██╔═══╝ ██╔══██╗██║   ██║    ██║╚██╔╝██║██╔══██║ ██╔██╗ 
 ██║     ██████╔╝    ██║     ██║  ██║╚██████╔╝    ██║ ╚═╝ ██║██║  ██║██╔╝ ██╗
 ╚═╝     ╚═════╝     ╚═╝     ╚═╝  ╚═╝ ╚═════╝     ╚═╝     ╚═╝╚═╝  ╚═╝╚═╝  ╚═╝
[/]
[bold magenta]╔════════════════════════════════════════════════════════════════════════╗
║      🔥 TOOL NUÔI FACEBOOK TỰ ĐỘNG - PRO MAX ULTRA EDITION 🔥           ║
║          💎 Selenium Browser + Human Behavior Simulation 💎             ║
║               ⚡ Version 3.0 | Made with ❤️ in Vietnam ⚡                ║
╚════════════════════════════════════════════════════════════════════════╝[/]
"""
    console.print(banner)


def create_stats_table():
    """Tạo bảng thống kê"""
    table = Table(box=box.ROUNDED, border_style="cyan", expand=True, show_header=True)
    table.add_column("📊 THỐNG KÊ", style="bold white", justify="center")
    table.add_column("SỐ LƯỢNG", style="bold green", justify="center")
    table.add_column("📊 THỐNG KÊ", style="bold white", justify="center")
    table.add_column("SỐ LƯỢNG", style="bold green", justify="center")
    
    table.add_row(
        "👍 Likes", f"[cyan]{stats.total_likes}[/]",
        "💬 Comments", f"[cyan]{stats.total_comments}[/]"
    )
    table.add_row(
        "❤️ Reactions", f"[magenta]{stats.total_reactions}[/]",
        "👥 Follows", f"[magenta]{stats.total_follows}[/]"
    )
    table.add_row(
        "🤝 Friends", f"[yellow]{stats.total_friends}[/]",
        "👨‍👩‍👧‍👦 Groups", f"[yellow]{stats.total_groups}[/]"
    )
    table.add_row(
        "📺 Videos", f"[blue]{stats.total_videos}[/]",
        "📖 Stories", f"[blue]{stats.total_stories}[/]"
    )
    table.add_row(
        "🖱️ Clicks", f"[green]{stats.total_clicks}[/]",
        "📜 Scrolls", f"[green]{stats.total_scrolls}[/]"
    )
    table.add_row(
        "⏱️ Runtime", f"[white]{stats.get_runtime()}[/]",
        "❌ Errors", f"[red]{stats.total_errors}[/]"
    )
    
    return table


def create_status_panel():
    """Tạo panel trạng thái"""
    content = Text()
    content.append("👤 Account: ", style="bold white")
    content.append(f"{stats.current_account}\n", style="cyan")
    content.append("🎯 Action: ", style="bold white")
    content.append(f"{stats.current_action}", style="yellow")
    
    return Panel(
        Align.center(content),
        title="[bold green]⚡ TRẠNG THÁI HIỆN TẠI[/]",
        border_style="green",
        box=box.ROUNDED
    )


def create_logs_panel():
    """Tạo panel logs"""
    if stats.logs:
        log_text = Text()
        for i, (color, msg) in enumerate(stats.logs):
            log_text.append(msg, style=color)
            if i < len(stats.logs) - 1:
                log_text.append("\n")
    else:
        log_text = Text("Chưa có log...", style="dim")
    
    return Panel(
        log_text,
        title="[bold blue]📋 NHẬT KÝ HOẠT ĐỘNG[/]",
        border_style="blue",
        box=box.ROUNDED
    )


def create_dashboard():
    """Tạo dashboard hoàn chỉnh - ĐÃ SỬA"""
    # Sử dụng Group để gom các panel lại
    dashboard_content = Group(
        create_stats_table(),
        Text(""),  # Khoảng cách
        create_status_panel(),
        Text(""),  # Khoảng cách
        create_logs_panel()
    )
    
    return Panel(
        dashboard_content,
        title="[bold magenta]🎮 FACEBOOK PRO MAX ULTRA - DASHBOARD[/]",
        border_style="magenta",
        box=box.DOUBLE,
        padding=(1, 2)
    )


# ══════════════════════════════════════════════════════════════════════
#                    HUMAN BEHAVIOR SIMULATION (ULTRA)
# ══════════════════════════════════════════════════════════════════════

class HumanBehavior:
    """Mô phỏng hành vi người dùng thực - ULTRA SMOOTH VERSION"""
    
    TYPING_PATTERNS = {
        'fast': (0.02, 0.06),
        'normal': (0.06, 0.12),
        'slow': (0.12, 0.22),
        'thinking': (0.3, 0.8),  # Pause khi suy nghĩ
    }
    
    EMOJIS = ['😀', '😂', '🥰', '😍', '👍', '❤️', '🔥', '💯', '✨', '🎉', '👏', '🙏', '💪', '😊', '🤗', 
              '🎊', '💕', '😘', '🌟', '💖', '👌', '🙌', '😄', '🤩', '💜', '💙', '💚', '🧡']
    
    TYPO_MAP = {
        'a': ['s', 'q', 'z'], 'b': ['v', 'n', 'g'], 'c': ['x', 'v', 'd'], 'd': ['s', 'f', 'e'],
        'e': ['w', 'r', 'd'], 'f': ['d', 'g', 'r'], 'g': ['f', 'h', 't'], 'h': ['g', 'j', 'y'],
        'i': ['u', 'o', 'k'], 'j': ['h', 'k', 'u'], 'k': ['j', 'l', 'i'], 'l': ['k', 'o', 'p'],
        'm': ['n', 'j', 'k'], 'n': ['b', 'm', 'h'], 'o': ['i', 'p', 'l'], 'p': ['o', 'l'],
        'q': ['w', 'a'], 'r': ['e', 't', 'f'], 's': ['a', 'd', 'w'], 't': ['r', 'y', 'g'],
        'u': ['y', 'i', 'j'], 'v': ['c', 'b', 'f'], 'w': ['q', 'e', 's'], 'x': ['z', 'c', 's'],
        'y': ['t', 'u', 'h'], 'z': ['a', 'x'],
    }
    
    # Patterns cho việc di chuyển chuột tự nhiên (Bezier curves)
    MOUSE_PROFILES = {
        'fast': {'steps': 15, 'variance': 2},
        'normal': {'steps': 25, 'variance': 5},
        'slow': {'steps': 40, 'variance': 8},
        'hesitant': {'steps': 50, 'variance': 15},
    }
    
    @staticmethod
    def bezier_curve(p0, p1, p2, p3, t):
        """Tính điểm trên đường cong Bezier bậc 3"""
        return (
            (1-t)**3 * p0 + 
            3 * (1-t)**2 * t * p1 + 
            3 * (1-t) * t**2 * p2 + 
            t**3 * p3
        )
    
    @staticmethod
    def generate_mouse_path(start_x, start_y, end_x, end_y, profile='normal'):
        """Tạo đường di chuyển chuột tự nhiên theo Bezier curve"""
        config = HumanBehavior.MOUSE_PROFILES.get(profile, HumanBehavior.MOUSE_PROFILES['normal'])
        steps = config['steps']
        variance = config['variance']
        
        # Tạo control points ngẫu nhiên
        mid_x = (start_x + end_x) / 2 + random.uniform(-variance * 10, variance * 10)
        mid_y = (start_y + end_y) / 2 + random.uniform(-variance * 10, variance * 10)
        
        ctrl1_x = start_x + (mid_x - start_x) * 0.5 + random.uniform(-variance * 5, variance * 5)
        ctrl1_y = start_y + (mid_y - start_y) * 0.5 + random.uniform(-variance * 5, variance * 5)
        ctrl2_x = mid_x + (end_x - mid_x) * 0.5 + random.uniform(-variance * 5, variance * 5)
        ctrl2_y = mid_y + (end_y - mid_y) * 0.5 + random.uniform(-variance * 5, variance * 5)
        
        path = []
        for i in range(steps + 1):
            t = i / steps
            # Thêm easing: chậm đầu, nhanh giữa, chậm cuối
            t = t * t * (3 - 2 * t)  # Smoothstep
            
            x = HumanBehavior.bezier_curve(start_x, ctrl1_x, ctrl2_x, end_x, t)
            y = HumanBehavior.bezier_curve(start_y, ctrl1_y, ctrl2_y, end_y, t)
            
            # Thêm noise nhỏ
            x += random.uniform(-variance, variance)
            y += random.uniform(-variance, variance)
            
            path.append((int(x), int(y)))
        
        return path
    
    @staticmethod
    def random_delay(min_sec=0.5, max_sec=2.0, distribution='gaussian'):
        """Delay ngẫu nhiên với nhiều phân phối"""
        if distribution == 'gaussian':
            mean = (min_sec + max_sec) / 2
            std = (max_sec - min_sec) / 4
            delay = random.gauss(mean, std)
        elif distribution == 'exponential':
            # Thiên về delay ngắn hơn
            scale = (max_sec - min_sec) / 3
            delay = min_sec + random.expovariate(1/scale)
        elif distribution == 'bimodal':
            # Hoặc rất nhanh, hoặc khá chậm (như người thật)
            if random.random() < 0.6:
                delay = random.uniform(min_sec, min_sec + (max_sec - min_sec) * 0.3)
            else:
                delay = random.uniform(min_sec + (max_sec - min_sec) * 0.7, max_sec)
        else:
            delay = random.uniform(min_sec, max_sec)
        
        delay = max(min_sec, min(max_sec, delay))
        time.sleep(delay)
        return delay
    
    @staticmethod
    def micro_delay(min_ms=10, max_ms=50):
        """Micro delay cho các thao tác nhỏ"""
        time.sleep(random.uniform(min_ms/1000, max_ms/1000))
    
    @staticmethod
    def typing_with_mistakes(text, mistake_rate=0.02):
        """Gõ chữ với lỗi typo như người thật - improved"""
        result = []
        word_count = 0
        
        for i, char in enumerate(text):
            # Tăng mistake rate khi gõ nhanh (sau vài ký tự)
            current_mistake_rate = mistake_rate
            if i > 5:
                current_mistake_rate *= 1.2
            
            # Đôi khi double-type một ký tự
            if random.random() < 0.01 and char.isalpha():
                result.append(('correct', char))
                result.append(('backspace', None))
            
            # Typo
            if random.random() < current_mistake_rate and char.lower() in HumanBehavior.TYPO_MAP:
                wrong_char = random.choice(HumanBehavior.TYPO_MAP[char.lower()])
                result.append(('wrong', wrong_char))
                
                # Đôi khi không nhận ra lỗi ngay
                if random.random() < 0.3:
                    # Gõ thêm 1-2 ký tự trước khi sửa
                    extra_chars = min(2, len(text) - i - 1)
                    for j in range(random.randint(0, extra_chars)):
                        if i + j + 1 < len(text):
                            result.append(('wrong_continue', text[i + j + 1]))
                    # Xóa tất cả và gõ lại
                    for _ in range(random.randint(0, extra_chars) + 1):
                        result.append(('backspace', None))
                else:
                    result.append(('backspace', None))
                
                result.append(('correct', char))
            else:
                result.append(('correct', char))
            
            # Pause sau mỗi từ (space)
            if char == ' ':
                word_count += 1
                if word_count % random.randint(3, 6) == 0:
                    result.append(('pause', 'thinking'))
    
        return result
    
    @staticmethod
    def get_typing_delay(char, pattern='normal', prev_char=None):
        """Tính delay gõ phím thông minh"""
        base_min, base_max = HumanBehavior.TYPING_PATTERNS.get(pattern, (0.06, 0.12))
        
        # Điều chỉnh theo ký tự
        if char in '.,!?;:':
            # Chậm hơn sau dấu câu
            return random.uniform(base_min * 1.5, base_max * 2)
        elif char == ' ':
            # Nhanh hơn cho space
            return random.uniform(base_min * 0.5, base_max * 0.7)
        elif char.isupper():
            # Chậm hơn cho chữ hoa (cần nhấn Shift)
            return random.uniform(base_min * 1.2, base_max * 1.4)
        elif prev_char and prev_char.lower() == char.lower():
            # Nhanh hơn khi gõ ký tự giống nhau
            return random.uniform(base_min * 0.6, base_max * 0.8)
        else:
            return random.uniform(base_min, base_max)
    
    @staticmethod
    def scroll_pattern(context='feed'):
        """Tạo pattern scroll như người thật - context aware"""
        if context == 'feed':
            patterns = [
                {'amount': random.randint(350, 550), 'pause': random.uniform(0.5, 1.5)},  # Đọc lướt
                {'amount': random.randint(150, 300), 'pause': random.uniform(1.5, 3.0)},  # Đọc kỹ
                {'amount': random.randint(500, 800), 'pause': random.uniform(0.3, 0.8)},  # Skip nhanh
                {'amount': random.randint(-100, -200), 'pause': random.uniform(0.5, 1.0)},  # Scroll ngược
            ]
            weights = [0.4, 0.3, 0.2, 0.1]
        elif context == 'video':
            patterns = [
                {'amount': random.randint(600, 900), 'pause': random.uniform(3, 8)},  # Xem video
                {'amount': random.randint(400, 600), 'pause': random.uniform(1, 3)},  # Lướt nhanh
            ]
            weights = [0.7, 0.3]
        elif context == 'story':
            patterns = [
                {'amount': 0, 'pause': random.uniform(3, 7)},  # Xem story
            ]
            weights = [1.0]
        else:
            patterns = [
                {'amount': random.randint(300, 500), 'pause': random.uniform(0.5, 1.5)},
            ]
            weights = [1.0]
        
        return random.choices(patterns, weights=weights)[0]
    
    @staticmethod
    def smooth_scroll(driver, amount, duration=0.5):
        """Scroll mượt mà với easing"""
        steps = max(10, abs(amount) // 30)
        step_amount = amount / steps
        step_delay = duration / steps
        
        for i in range(steps):
            # Easing: chậm đầu, nhanh giữa, chậm cuối
            progress = i / steps
            easing = math.sin(progress * math.pi)  # Sine easing
            current_step = step_amount * (0.5 + easing * 0.5)
            
            driver.execute_script(f"window.scrollBy(0, {current_step});")
            time.sleep(step_delay * random.uniform(0.8, 1.2))
        
        return True
    
    @staticmethod
    def add_random_emoji(text, probability=0.3, max_emojis=2):
        """Thêm emoji ngẫu nhiên - improved"""
        if random.random() < probability:
            num_emojis = random.randint(1, max_emojis)
            emojis = random.sample(HumanBehavior.EMOJIS, num_emojis)
            
            # Đặt emoji ở đầu, cuối, hoặc cả hai
            position = random.choice(['end', 'start', 'both'])
            if position == 'end':
                return f"{text} {''.join(emojis)}"
            elif position == 'start':
                return f"{''.join(emojis)} {text}"
            else:
                return f"{emojis[0]} {text} {emojis[-1] if len(emojis) > 1 else ''}"
        return text
    
    @staticmethod
    def generate_natural_comment(base_comments: List[str]) -> str:
        """Tạo comment tự nhiên hơn"""
        comment = random.choice(base_comments)
        
        # Biến đổi nhẹ
        variations = [
            lambda t: t,
            lambda t: t + "!",
            lambda t: t + " 👍",
            lambda t: t.lower(),
            lambda t: t + " ạ" if random.random() < 0.3 else t,
            lambda t: "Ôi " + t.lower() if random.random() < 0.2 else t,
            lambda t: t + " quá" if "quá" not in t.lower() else t,
        ]
        
        comment = random.choice(variations)(comment)
        comment = HumanBehavior.add_random_emoji(comment, probability=0.4)
        
        return comment
    
    @staticmethod
    def reading_time(content_length: int) -> float:
        """Tính thời gian đọc tự nhiên"""
        # Trung bình 200-250 từ/phút, ~5 ký tự/từ
        words = content_length / 5
        reading_speed = random.uniform(180, 280)  # words per minute
        base_time = (words / reading_speed) * 60
        
        # Thêm variance
        return base_time * random.uniform(0.7, 1.5) + random.uniform(0.5, 2.0)
    
    @staticmethod
    def should_interact(probability: float = 0.3) -> bool:
        """Quyết định có tương tác không (mô phỏng quyết định của người)"""
        # Người thật không tương tác với mọi thứ
        return random.random() < probability


# ══════════════════════════════════════════════════════════════════════
#                    FACEBOOK BROWSER PRO MAX ULTRA
# ══════════════════════════════════════════════════════════════════════

class FacebookProMax:
    """Class điều khiển Facebook với trình duyệt thật - ULTRA VERSION"""
    
    SELECTORS = {
        'like_button': [
            "//div[@aria-label='Thích']",
            "//div[@aria-label='Like']", 
            "//span[text()='Thích']/ancestor::div[@role='button']",
            "//div[contains(@aria-label, 'thích')]",
            "//div[contains(@aria-label, 'like')]",
            "//span[contains(text(), 'Thích')]/ancestor::div[@role='button']",
        ],
        'liked_button': [
            "//div[@aria-label='Bỏ thích']",
            "//div[@aria-label='Unlike']",
            "//div[contains(@aria-label, 'Đã thích')]",
        ],
        'comment_button': [
            "//div[@aria-label='Viết bình luận']",
            "//span[text()='Bình luận']/ancestor::div[@role='button']",
            "//div[contains(@aria-label, 'bình luận')]",
            "//span[contains(text(), 'Bình luận')]/ancestor::div[@role='button']",
        ],
        'comment_box': [
            "//div[@aria-label='Viết bình luận...']",
            "//div[@aria-label='Write a comment...']",
            "//div[@contenteditable='true'][@role='textbox']",
            "//div[contains(@aria-label, 'bình luận')][@contenteditable='true']",
            "//form//div[@contenteditable='true']",
        ],
        'add_friend_button': [
            "//div[@aria-label='Thêm bạn bè']",
            "//span[text()='Thêm bạn bè']/ancestor::div[@role='button']",
            "//div[contains(@aria-label, 'Thêm bạn')]",
            "//span[contains(text(), 'Thêm bạn')]/ancestor::div[@role='button']",
        ],
        'follow_button': [
            "//div[@aria-label='Theo dõi']",
            "//span[text()='Theo dõi']/ancestor::div[@role='button']",
            "//div[contains(@aria-label, 'Theo dõi')]",
            "//span[contains(text(), 'Theo dõi')]/ancestor::div[@role='button']",
        ],
        'join_group_button': [
            "//div[@aria-label='Tham gia nhóm']",
            "//span[text()='Tham gia']/ancestor::div[@role='button']",
            "//div[contains(@aria-label, 'Tham gia')]",
            "//span[contains(text(), 'Tham gia')]/ancestor::div[@role='button']",
        ],
        'story_container': [
            "//div[@aria-label='Stories']",
            "//div[contains(@aria-label, 'story')]",
            "//div[@role='button'][contains(@aria-label, 'Story')]",
        ],
        'video_container': [
            "//div[@data-pagelet='WatchPermalinkVideo']",
            "//video",
            "//div[contains(@class, 'video')]",
        ],
        'post_container': [
            "//div[@data-pagelet='FeedUnit']",
            "//div[@role='article']",
            "//div[contains(@data-pagelet, 'Feed')]",
        ],
        'reaction_popup': [
            "//div[@aria-label='Reactions']",
            "//div[contains(@aria-label, 'reaction')]",
        ],
        'error_indicators': [
            "//span[contains(text(), 'Đã xảy ra lỗi')]",
            "//span[contains(text(), 'Something went wrong')]",
            "//div[contains(text(), 'thử lại')]",
        ],
        'rate_limit_indicators': [
            "//span[contains(text(), 'tạm thời bị chặn')]",
            "//span[contains(text(), 'temporarily blocked')]",
            "//div[contains(text(), 'quá nhiều')]",
        ],
    }
    
    VN_NAMES = [
        "Nguyễn Văn An", "Trần Thị Bình", "Lê Văn Cường", "Phạm Thị Dung", 
        "Hoàng Văn Em", "Huỳnh Thị Hoa", "Phan Văn Giang", "Vũ Thị Hạnh",
        "Đỗ Văn Khánh", "Ngô Thị Lan", "Đặng Văn Minh", "Võ Thị Nga",
        "Bùi Văn Phúc", "Đinh Thị Quỳnh", "Lý Văn Sơn", "Mai Thị Trang",
        "Hồ Văn Uy", "Dương Thị Vân", "Trịnh Văn Xuân", "Cao Thị Yến",
    ]
    
    SAMPLE_COMMENTS = [
        "Hay quá!", "Tuyệt vời luôn", "Cảm ơn bạn nhé", "Quá đỉnh",
        "Mình thích bài này", "Chia sẻ rất bổ ích", "Cảm ơn đã chia sẻ",
        "Rất hay và ý nghĩa", "Bài viết tuyệt vời", "Đồng ý với bạn",
        "Hay lắm", "Quá xuất sắc", "Like mạnh", "Chuẩn luôn",
        "Chất lượng quá", "Tuyệt cú mèo", "Hay như này thì thua",
    ]
    
    USER_AGENTS = [
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/121.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/119.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/121.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:122.0) Gecko/20100101 Firefox/122.0",
    ]
    
    def __init__(self, cookie_str: str, proxy: Optional[ProxyConfig] = None):
        self.cookie_str = cookie_str
        self.proxy = proxy
        self.driver = None
        self.wait = None
        self.actions = None
        self.id = ""
        self.name = ""
        self.session_id = hashlib.md5(f"{cookie_str}{time.time()}".encode()).hexdigest()[:8]
        
        # Tracking
        self.action_count = 0
        self.error_count = 0
        self.last_action_time = None
        self.rate_limited = False
        self.rate_limit_until = None
        
        # Adaptive settings
        self.base_delay = 1.0
        self.current_delay_multiplier = 1.0
        self.max_retries = 3
        
        if 'c_user=' in cookie_str:
            self.id = cookie_str.split('c_user=')[1].split(';')[0]
    
    def setup_browser(self, headless: bool = False) -> bool:
        """Khởi tạo trình duyệt với anti-detection và proxy support"""
        try:
            stats.current_action = "🌐 Đang khởi tạo trình duyệt..."
            
            options = uc.ChromeOptions()
            
            # Window settings
            if not headless:
                options.add_argument("--start-maximized")
            else:
                options.add_argument("--headless=new")
                options.add_argument("--window-size=1920,1080")
            
            # Anti-detection
            options.add_argument("--disable-blink-features=AutomationControlled")
            options.add_argument("--disable-infobars")
            options.add_argument("--disable-notifications")
            options.add_argument("--disable-popup-blocking")
            options.add_argument("--no-first-run")
            options.add_argument("--no-default-browser-check")
            options.add_argument("--disable-extensions")
            options.add_argument("--disable-gpu")
            options.add_argument("--disable-dev-shm-usage")
            options.add_argument("--no-sandbox")
            options.add_argument("--ignore-certificate-errors")
            options.add_argument("--allow-running-insecure-content")
            
            # Randomize fingerprint
            user_agent = random.choice(self.USER_AGENTS)
            options.add_argument(f"user-agent={user_agent}")
            
            # Language
            options.add_argument("--lang=vi-VN,vi;q=0.9,en;q=0.8")
            
            # Proxy support
            if self.proxy:
                proxy_str = self.proxy.selenium_proxy
                if self.proxy.proxy_type in ['socks4', 'socks5']:
                    options.add_argument(f"--proxy-server={self.proxy.proxy_type}://{proxy_str}")
                else:
                    options.add_argument(f"--proxy-server={proxy_str}")
                
                stats.add_log(f"Sử dụng proxy: {self.proxy.host}:{self.proxy.port}", "info")
            
            # Create driver
            self.driver = uc.Chrome(options=options, use_subprocess=True)
            self.wait = WebDriverWait(self.driver, 15)
            self.actions = ActionChains(self.driver)
            
            # Randomize window size
            width = random.choice([1366, 1440, 1536, 1920])
            height = random.choice([768, 900, 1024, 1080])
            self.driver.set_window_size(width, height)
            
            # Execute anti-detection scripts
            self._inject_anti_detection()
            
            stats.add_log(f"Trình duyệt OK [{self.session_id}]", "success")
            return True
            
        except Exception as e:
            stats.add_log(f"Lỗi khởi tạo: {str(e)[:40]}", "error")
            stats.total_errors += 1
            return False
    
    def _inject_anti_detection(self):
        """Inject scripts để vượt qua detection"""
        try:
            # Override webdriver property
            self.driver.execute_script("""
                Object.defineProperty(navigator, 'webdriver', {
                    get: () => undefined
                });
            """)
            
            # Override plugins
            self.driver.execute_script("""
                Object.defineProperty(navigator, 'plugins', {
                    get: () => [1, 2, 3, 4, 5]
                });
            """)
            
            # Override languages
            self.driver.execute_script("""
                Object.defineProperty(navigator, 'languages', {
                    get: () => ['vi-VN', 'vi', 'en-US', 'en']
                });
            """)
            
        except Exception:
            pass
    
    def add_cookies(self) -> bool:
        """Thêm cookies vào trình duyệt - improved"""
        try:
            stats.current_action = "🍪 Đang thêm cookies..."
            
            self.driver.get("https://www.facebook.com")
            HumanBehavior.random_delay(2, 4)
            self.driver.delete_all_cookies()
            
            success_count = 0
            for cookie in self.cookie_str.split(';'):
                cookie = cookie.strip()
                if '=' in cookie:
                    name, value = cookie.split('=', 1)
                    try:
                        cookie_dict = {
                            'name': name.strip(),
                            'value': value.strip(),
                            'domain': '.facebook.com',
                            'path': '/',
                            'secure': True,
                            'httpOnly': True if name.strip() in ['c_user', 'xs'] else False
                        }
                        self.driver.add_cookie(cookie_dict)
                        success_count += 1
                    except Exception:
                        pass
            
            stats.add_log(f"Đã thêm {success_count} cookies", "info")
            return success_count > 0
            
        except Exception as e:
            stats.add_log(f"Lỗi cookie: {str(e)[:30]}", "error")
            return False
    
    def check_login(self) -> bool:
        """Kiểm tra đăng nhập với better error handling"""
        try:
            stats.current_action = "🔐 Đang kiểm tra đăng nhập..."
            
            self.driver.get("https://www.facebook.com")
            HumanBehavior.random_delay(3, 5)
            
            current_url = self.driver.current_url.lower()
            
            # Check login page
            if "login" in current_url or "/login" in current_url:
                stats.add_log("Cookie hết hạn - cần đăng nhập lại", "error")
                return False
            
            # Check checkpoint
            if "checkpoint" in current_url:
                stats.add_log("Tài khoản bị checkpoint!", "error")
                return False
            
            # Check disabled
            if "disabled" in current_url or "suspended" in current_url:
                stats.add_log("Tài khoản bị vô hiệu hóa!", "error")
                return False
            
            # Get account name
            try:
                self.driver.get(f"https://www.facebook.com/{self.id}")
                HumanBehavior.random_delay(2, 3)
                title = self.driver.title
                if " | " in title:
                    self.name = title.split(" | ")[0]
                elif " - " in title:
                    self.name = title.split(" - ")[0]
                else:
                    self.name = title[:30]
            except Exception:
                self.name = f"User_{self.id[:6]}"
            
            stats.current_account = f"{self.name} ({self.id})"
            stats.add_log(f"Đăng nhập: {self.name}", "success")
            return True
            
        except Exception as e:
            stats.add_log(f"Lỗi login: {str(e)[:30]}", "error")
            return False
    
    def check_rate_limit(self) -> bool:
        """Kiểm tra xem có bị rate limit không"""
        try:
            indicators = self.find_elements_safe(self.SELECTORS['rate_limit_indicators'], timeout=2)
            if indicators:
                self.rate_limited = True
                self.rate_limit_until = datetime.now() + timedelta(minutes=15)
                stats.add_log("Phát hiện rate limit!", "warning")
                return True
            return False
        except Exception:
            return False
    
    def check_error(self) -> bool:
        """Kiểm tra lỗi trên trang"""
        try:
            indicators = self.find_elements_safe(self.SELECTORS['error_indicators'], timeout=2)
            return len(indicators) > 0
        except Exception:
            return False
    
    def is_rate_limited(self) -> bool:
        """Kiểm tra trạng thái rate limit"""
        if not self.rate_limited:
            return False
        if self.rate_limit_until and datetime.now() > self.rate_limit_until:
            self.rate_limited = False
            self.rate_limit_until = None
            return False
        return True
    
    def adaptive_delay(self):
        """Delay thông minh dựa trên trạng thái"""
        base = self.base_delay * self.current_delay_multiplier
        
        # Tăng delay nếu có nhiều error
        if self.error_count > 3:
            base *= 1.5
        
        # Tăng delay nếu gần rate limit
        if self.action_count > 20:
            base *= 1.2
        
        delay = base * random.uniform(0.8, 1.4)
        HumanBehavior.random_delay(delay, delay * 2)
    
    def find_element_safe(self, selectors, timeout=5, clickable=False):
        """Tìm element an toàn với retry"""
        if isinstance(selectors, str):
            selectors = [selectors]
        
        for selector in selectors:
            try:
                condition = EC.element_to_be_clickable if clickable else EC.presence_of_element_located
                element = WebDriverWait(self.driver, timeout).until(
                    condition((By.XPATH, selector))
                )
                return element
            except (TimeoutException, NoSuchElementException):
                continue
            except StaleElementReferenceException:
                HumanBehavior.micro_delay(100, 200)
                continue
            except Exception:
                continue
        return None
    
    def find_elements_safe(self, selectors, timeout=5):
        """Tìm nhiều elements với retry"""
        if isinstance(selectors, str):
            selectors = [selectors]
        
        all_elements = []
        for selector in selectors:
            try:
                elements = WebDriverWait(self.driver, timeout).until(
                    EC.presence_of_all_elements_located((By.XPATH, selector))
                )
                if elements:
                    all_elements.extend(elements)
            except (TimeoutException, NoSuchElementException):
                continue
            except Exception:
                continue
        
        # Remove duplicates based on location
        unique_elements = []
        seen_locations = set()
        for elem in all_elements:
            try:
                loc = (elem.location['x'], elem.location['y'])
                if loc not in seen_locations:
                    seen_locations.add(loc)
                    unique_elements.append(elem)
            except Exception:
                continue
        
        return unique_elements
    
    def human_scroll(self, direction='down', amount=None, context='feed'):
        """Scroll mượt mà như người thật"""
        stats.current_action = "📜 Đang lướt trang..."
        
        if amount is None:
            pattern = HumanBehavior.scroll_pattern(context)
            amount = pattern['amount']
        
        if direction == 'up':
            amount = -abs(amount)
        
        # Smooth scroll với easing
        HumanBehavior.smooth_scroll(self.driver, amount, random.uniform(0.3, 0.6))
        
        stats.total_scrolls += 1
        
        # Pause sau scroll (đọc content)
        if abs(amount) > 300:
            HumanBehavior.random_delay(0.5, 1.5, 'bimodal')
        else:
            HumanBehavior.random_delay(0.2, 0.5)
    
    def human_click(self, element, retry=True) -> bool:
        """Click như người thật với retry logic"""
        max_attempts = 3 if retry else 1
        
        for attempt in range(max_attempts):
            try:
                stats.current_action = "🖱️ Đang click..."
                
                # Scroll element vào view
                self.driver.execute_script(
                    "arguments[0].scrollIntoView({block: 'center', behavior: 'smooth'});", 
                    element
                )
                HumanBehavior.random_delay(0.2, 0.4)
                
                # Di chuyển chuột với đường cong tự nhiên
                try:
                    self.actions.move_to_element(element).perform()
                    HumanBehavior.random_delay(0.1, 0.3)
                except Exception:
                    pass
                
                # Click
                try:
                    element.click()
                except ElementClickInterceptedException:
                    # Thử JS click
                    self.driver.execute_script("arguments[0].click();", element)
                
                stats.total_clicks += 1
                self.action_count += 1
                self.last_action_time = datetime.now()
                
                HumanBehavior.random_delay(0.3, 0.7)
                return True
                
            except StaleElementReferenceException:
                HumanBehavior.random_delay(0.3, 0.5)
                continue
            except ElementNotInteractableException:
                # Thử scroll lại
                HumanBehavior.random_delay(0.2, 0.4)
                continue
            except Exception as e:
                if attempt == max_attempts - 1:
                    self.error_count += 1
                continue
        
        return False
    
    def human_type(self, element, text, slow=False):
        """Gõ chữ như người thật - ultra smooth"""
        stats.current_action = f"⌨️ Đang gõ: {text[:20]}..."
        
        try:
            element.click()
            HumanBehavior.random_delay(0.2, 0.4)
        except Exception:
            try:
                self.driver.execute_script("arguments[0].focus();", element)
            except Exception:
                pass
        
        typing_sequence = HumanBehavior.typing_with_mistakes(text, mistake_rate=0.015)
        pattern = 'slow' if slow else random.choice(['normal', 'fast'])
        
        prev_char = None
        for action, char in typing_sequence:
            try:
                if action == 'backspace':
                    element.send_keys(Keys.BACKSPACE)
                    HumanBehavior.random_delay(0.08, 0.15)
                elif action == 'pause':
                    # Thinking pause
                    HumanBehavior.random_delay(0.4, 1.0)
                elif action == 'wrong_continue':
                    if char:
                        element.send_keys(char)
                        time.sleep(HumanBehavior.get_typing_delay(char, pattern, prev_char))
                elif char:
                    element.send_keys(char)
                    delay = HumanBehavior.get_typing_delay(char, pattern, prev_char)
                    time.sleep(delay)
                    prev_char = char
            except Exception:
                continue
    
    def human_hold_click(self, element, duration=1.5) -> bool:
        """Giữ click cho reaction - improved"""
        try:
            # Scroll vào view
            self.driver.execute_script(
                "arguments[0].scrollIntoView({block: 'center', behavior: 'smooth'});", 
                element
            )
            HumanBehavior.random_delay(0.3, 0.5)
            
            # Move to element
            self.actions.move_to_element(element).perform()
            HumanBehavior.random_delay(0.2, 0.4)
            
            # Hold click
            self.actions.click_and_hold(element).perform()
            
            # Wait với variance
            actual_duration = duration * random.uniform(0.9, 1.3)
            time.sleep(actual_duration)
            
            return True
            
        except Exception:
            try:
                self.actions.release().perform()
            except Exception:
                pass
            return False
    
    def safe_navigate(self, url: str, max_retries: int = 3) -> bool:
        """Navigate an toàn với retry"""
        for attempt in range(max_retries):
            try:
                self.driver.get(url)
                HumanBehavior.random_delay(2, 4)
                
                # Check for errors
                if self.check_error():
                    stats.add_log("Phát hiện lỗi trang, thử lại...", "warning")
                    continue
                
                if self.check_rate_limit():
                    return False
                
                return True
                
            except TimeoutException:
                HumanBehavior.random_delay(1, 2)
                continue
            except WebDriverException as e:
                if "net::ERR" in str(e):
                    stats.add_log("Lỗi mạng, thử lại...", "warning")
                    HumanBehavior.random_delay(2, 4)
                    continue
                raise
        
        return False
    
    def go_newsfeed(self) -> bool:
        """Vào News Feed với behavior tự nhiên"""
        stats.current_action = "🏠 Đang vào News Feed..."
        
        if not self.safe_navigate("https://www.facebook.com"):
            return False
        
        # Scroll tự nhiên như đang đọc
        scroll_count = random.randint(2, 5)
        for i in range(scroll_count):
            pattern = HumanBehavior.scroll_pattern('feed')
            self.human_scroll('down', pattern['amount'])
            
            # Đôi khi pause lâu hơn (đọc bài)
            if random.random() < 0.3:
                HumanBehavior.random_delay(2, 5)
            else:
                time.sleep(pattern['pause'])
        
        return True
    
    def wait_for_content(self, selector_key: str, timeout: int = 10) -> bool:
        """Chờ content load với smart waiting"""
        selectors = self.SELECTORS.get(selector_key, [])
        if not selectors:
            return False
        
        start_time = time.time()
        while time.time() - start_time < timeout:
            elements = self.find_elements_safe(selectors, timeout=2)
            if elements:
                return True
            
            # Scroll một chút để trigger lazy load
            self.human_scroll('down', random.randint(100, 200))
            HumanBehavior.random_delay(0.5, 1)
        
        return False
    
    def like_posts(self, count=1):
        """Like bài viết"""
        stats.current_action = "👍 Đang tìm bài để like..."
        
        success = 0
        self.go_newsfeed()
        
        for _ in range(count * 3):
            if success >= count:
                break
            
            self.human_scroll('down', random.randint(200, 500))
            HumanBehavior.random_delay(1, 2)
            
            buttons = self.find_elements_safe(self.SELECTORS['like_button'])
            
            for btn in buttons[:5]:
                try:
                    aria = btn.get_attribute('aria-label') or ""
                    if 'Thích' in aria or 'Like' in aria:
                        if self.human_click(btn):
                            stats.total_likes += 1
                            success += 1
                            stats.add_log(f"Like bài viết thành công", "success")
                            HumanBehavior.random_delay(2, 4)
                            break
                except:
                    continue
        
        return success
    
    def reaction_posts(self, reaction_type="LOVE", count=1):
        """Thả cảm xúc"""
        stats.current_action = f"❤️ Đang thả {reaction_type}..."
        
        reaction_labels = {
            "LIKE": "Thích", "LOVE": "Yêu thích", "CARE": "Thương thương",
            "HAHA": "Haha", "WOW": "Wow", "SAD": "Buồn", "ANGRY": "Phẫn nộ"
        }
        
        success = 0
        self.go_newsfeed()
        
        for _ in range(count * 3):
            if success >= count:
                break
            
            self.human_scroll('down', random.randint(200, 500))
            buttons = self.find_elements_safe(self.SELECTORS['like_button'])
            
            for btn in buttons[:3]:
                try:
                    if self.human_hold_click(btn, 1.5):
                        HumanBehavior.random_delay(0.5, 0.8)
                        
                        label = reaction_labels.get(reaction_type, "Thích")
                        reaction_btn = self.find_element_safe(f"//div[@aria-label='{label}']")
                        
                        if reaction_btn:
                            reaction_btn.click()
                            stats.total_reactions += 1
                            success += 1
                            stats.add_log(f"Thả {reaction_type} thành công", "success")
                            HumanBehavior.random_delay(2, 4)
                            break
                        else:
                            self.actions.release().perform()
                except:
                    try:
                        self.actions.release().perform()
                    except:
                        pass
        
        return success
    
    def comment_posts(self, texts=None, count=1):
        """Comment bài viết"""
        if texts is None:
            texts = self.SAMPLE_COMMENTS
        
        stats.current_action = "💬 Đang tìm bài để comment..."
        
        success = 0
        self.go_newsfeed()
        
        for _ in range(count * 3):
            if success >= count:
                break
            
            self.human_scroll('down', random.randint(300, 600))
            HumanBehavior.random_delay(1, 2)
            
            buttons = self.find_elements_safe(self.SELECTORS['comment_button'])
            
            for btn in buttons[:3]:
                try:
                    if self.human_click(btn):
                        HumanBehavior.random_delay(1, 2)
                        
                        comment_box = self.find_element_safe(self.SELECTORS['comment_box'])
                        
                        if comment_box:
                            text = random.choice(texts)
                            text = HumanBehavior.add_random_emoji(text, 0.4)
                            
                            self.human_type(comment_box, text)
                            HumanBehavior.random_delay(0.5, 1)
                            
                            comment_box.send_keys(Keys.ENTER)
                            
                            stats.total_comments += 1
                            success += 1
                            stats.add_log(f"Comment: {text[:25]}...", "success")
                            HumanBehavior.random_delay(3, 5)
                            break
                except:
                    continue
        
        return success
    
    def search_user(self, name):
        """Tìm kiếm người dùng"""
        stats.current_action = f"🔍 Đang tìm: {name}..."
        
        try:
            url = f"https://www.facebook.com/search/people/?q={name.replace(' ', '%20')}"
            self.driver.get(url)
            HumanBehavior.random_delay(3, 5)
            self.human_scroll('down', random.randint(200, 400))
            return True
        except:
            return False
    
    def add_friends(self, count=1):
        """Gửi lời mời kết bạn"""
        stats.current_action = "🤝 Đang gửi lời mời kết bạn..."
        
        success = 0
        
        for _ in range(count * 2):
            if success >= count:
                break
            
            name = random.choice(self.VN_NAMES)
            self.search_user(name)
            HumanBehavior.random_delay(2, 4)
            
            buttons = self.find_elements_safe(self.SELECTORS['add_friend_button'])
            
            for btn in buttons[:3]:
                try:
                    if self.human_click(btn):
                        stats.total_friends += 1
                        success += 1
                        stats.add_log(f"Gửi kết bạn: {name}", "success")
                        HumanBehavior.random_delay(3, 5)
                        break
                except:
                    continue
        
        return success
    
    def follow_users(self, count=1):
        """Theo dõi người dùng"""
        stats.current_action = "👥 Đang theo dõi..."
        
        success = 0
        
        for _ in range(count * 2):
            if success >= count:
                break
            
            name = random.choice(self.VN_NAMES)
            self.search_user(name)
            HumanBehavior.random_delay(2, 4)
            
            buttons = self.find_elements_safe(self.SELECTORS['follow_button'])
            
            for btn in buttons[:3]:
                try:
                    if self.human_click(btn):
                        stats.total_follows += 1
                        success += 1
                        stats.add_log(f"Theo dõi: {name}", "success")
                        HumanBehavior.random_delay(3, 5)
                        break
                except:
                    continue
        
        return success
    
    def join_groups(self, keywords=None, count=1):
        """Tham gia nhóm"""
        if keywords is None:
            keywords = ["Hội yêu thích", "Cộng đồng", "Nhóm chia sẻ"]
        
        stats.current_action = "👨‍👩‍👧‍👦 Đang tìm nhóm..."
        
        success = 0
        
        for _ in range(count * 2):
            if success >= count:
                break
            
            keyword = random.choice(keywords)
            url = f"https://www.facebook.com/search/groups/?q={keyword.replace(' ', '%20')}"
            self.driver.get(url)
            
            HumanBehavior.random_delay(3, 5)
            self.human_scroll('down', random.randint(200, 400))
            
            buttons = self.find_elements_safe(self.SELECTORS['join_group_button'])
            
            for btn in buttons[:3]:
                try:
                    if self.human_click(btn):
                        stats.total_groups += 1
                        success += 1
                        stats.add_log(f"Tham gia nhóm: {keyword}", "success")
                        HumanBehavior.random_delay(3, 5)
                        break
                except:
                    continue
        
        return success
    
    def watch_videos(self, duration=30):
        """Xem video"""
        stats.current_action = "📺 Đang xem video..."
        
        try:
            self.driver.get("https://www.facebook.com/watch")
            HumanBehavior.random_delay(3, 5)
            
            start_time = time.time()
            
            while time.time() - start_time < duration:
                self.human_scroll('down', random.randint(400, 700))
                watch_time = random.randint(5, 10)
                stats.current_action = f"📺 Đang xem video... {int(duration - (time.time() - start_time))}s"
                time.sleep(watch_time)
                stats.total_videos += 1
            
            stats.add_log(f"Xem video {duration}s xong", "success")
            return True
        except:
            return False
    
    def view_stories(self, count=5):
        """Xem stories"""
        stats.current_action = "📖 Đang xem Stories..."
        
        try:
            self.driver.get("https://www.facebook.com/stories")
            HumanBehavior.random_delay(3, 5)
            
            for i in range(count):
                stories = self.find_elements_safe("//div[@aria-label='Open Story']")
                
                if stories:
                    try:
                        self.human_click(random.choice(stories))
                        HumanBehavior.random_delay(3, 6)
                        stats.total_stories += 1
                    except:
                        pass
                
                HumanBehavior.random_delay(2, 4)
            
            stats.add_log(f"Xem {count} stories", "success")
            return True
        except:
            return False
    
    def browse_marketplace(self, duration=20):
        """Lướt Marketplace"""
        stats.current_action = "🛒 Đang lướt Marketplace..."
        
        try:
            self.driver.get("https://www.facebook.com/marketplace")
            HumanBehavior.random_delay(3, 5)
            
            start_time = time.time()
            
            while time.time() - start_time < duration:
                self.human_scroll('down', random.randint(300, 600))
                HumanBehavior.random_delay(2, 4)
            
            stats.add_log(f"Lướt Marketplace {duration}s", "success")
            return True
        except:
            return False
    
    def random_browse(self):
        """Lướt ngẫu nhiên"""
        pages = [
            ("https://www.facebook.com", "News Feed"),
            ("https://www.facebook.com/watch", "Watch"),
            ("https://www.facebook.com/marketplace", "Marketplace"),
            ("https://www.facebook.com/groups/feed", "Groups"),
        ]
        
        page_url, page_name = random.choice(pages)
        stats.current_action = f"🌐 Đang lướt {page_name}..."
        
        try:
            self.driver.get(page_url)
            HumanBehavior.random_delay(3, 5)
            
            for _ in range(random.randint(3, 6)):
                self.human_scroll(
                    'down' if random.random() > 0.2 else 'up',
                    random.randint(200, 600)
                )
                HumanBehavior.random_delay(1, 3)
            
            stats.add_log(f"Lướt {page_name}", "success")
            return True
        except:
            return False
    
    def close(self):
        """Đóng trình duyệt"""
        if self.driver:
            try:
                self.driver.quit()
            except:
                pass


# ══════════════════════════════════════════════════════════════════════
#                         MAIN PROGRAM (GUI)
# ══════════════════════════════════════════════════════════════════════

def input_styled(prompt, color="cyan"):
    """Giữ lại cho tương thích CLI (không dùng trong GUI)"""
    console.print(f"[bold {color}]► {prompt}:[/] ", end="")
    return input()

def load_cookies_from_file(path="fb_promax_config.json"):
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
                return data.get("cookies", [])
        except:
            return []
    return []

def save_cookies_to_file(cookies, path="fb_promax_config.json"):
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump({"cookies": cookies}, f, ensure_ascii=False, indent=2)
        return True
    except:
        return False

class OmegaApp(ctk.CTk):
    def __init__(self):
        super().__init__()
        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")
        self.title("Facebook Pro Max Omega Tool - CustomTkinter")
        self.geometry("1200x720")
        self.minsize(1100, 650)

        # Data bindings
        self.cookies = load_cookies_from_file()
        self.tasks = {
            "like": ctk.BooleanVar(value=True),
            "reaction": ctk.BooleanVar(value=False),
            "comment": ctk.BooleanVar(value=False),
            "follow": ctk.BooleanVar(value=False),
            "add_friend": ctk.BooleanVar(value=False),
            "join_group": ctk.BooleanVar(value=False),
            "watch_video": ctk.BooleanVar(value=False),
            "view_story": ctk.BooleanVar(value=False),
            "marketplace": ctk.BooleanVar(value=False),
            "random_browse": ctk.BooleanVar(value=True),
        }
        self.delay_min = ctk.IntVar(value=3)
        self.delay_max = ctk.IntVar(value=8)
        self.jobs_per_account = ctk.IntVar(value=20)
        self.rest_after = ctk.IntVar(value=5)
        self.rest_time = ctk.IntVar(value=30)

        self.reaction_options = {
            "LIKE": ctk.BooleanVar(value=True),
            "LOVE": ctk.BooleanVar(value=False),
            "CARE": ctk.BooleanVar(value=False),
            "HAHA": ctk.BooleanVar(value=False),
            "WOW": ctk.BooleanVar(value=False),
            "SAD": ctk.BooleanVar(value=False),
            "ANGRY": ctk.BooleanVar(value=False),
        }
        self.comments_text = ctk.StringVar(value="Hay quá!;Tuyệt vời luôn;Cảm ơn bạn nhé;Quá đỉnh")

        # Build UI
        self._build_layout()
        # Start UI updater
        self.after(500, self._tick_update)

        self.worker_thread = None

    def _build_layout(self):
        self.grid_columnconfigure(1, weight=1)
        self.grid_rowconfigure(0, weight=1)

        # Sidebar
        sidebar = ctk.CTkFrame(self, corner_radius=12)
        sidebar.grid(row=0, column=0, sticky="nsw", padx=10, pady=10)
        sidebar.grid_rowconfigure(6, weight=1)

        title = ctk.CTkLabel(sidebar, text="Omega Tool", font=ctk.CTkFont(size=20, weight="bold"))
        title.grid(row=0, column=0, padx=12, pady=(12, 6), sticky="w")

        # Cookie manager
        ctk.CTkLabel(sidebar, text="Cookies (mỗi dòng 1 cookie):").grid(row=1, column=0, sticky="w", padx=12)
        self.cookie_text = ctk.CTkTextbox(sidebar, width=320, height=160)
        self.cookie_text.grid(row=2, column=0, padx=12, pady=6)
        self._set_cookie_text(self.cookies)

        cookie_btns = ctk.CTkFrame(sidebar)
        cookie_btns.grid(row=3, column=0, padx=12, pady=(0, 8), sticky="we")
        ctk.CTkButton(cookie_btns, text="Lưu", command=self._save_cookies, width=70).pack(side="left", padx=3)
        ctk.CTkButton(cookie_btns, text="Tải", command=self._load_cookies, width=70).pack(side="left", padx=3)
        ctk.CTkButton(cookie_btns, text="Mở file", command=self._open_cookie_file, width=70).pack(side="left", padx=3)
        ctk.CTkButton(cookie_btns, text="Xóa", command=self._clear_cookies, width=70, fg_color="#7b1e1e").pack(side="left", padx=3)

        # Tasks
        tasks_frame = ctk.CTkFrame(sidebar)
        tasks_frame.grid(row=4, column=0, padx=12, pady=8, sticky="we")
        ctk.CTkLabel(tasks_frame, text="Tác vụ", font=ctk.CTkFont(weight="bold")).grid(row=0, column=0, sticky="w", padx=8, pady=(8,0))
        r = 1
        for key, label in [
            ("like","Like"),("reaction","Reaction"),("comment","Comment"),
            ("follow","Follow"),("add_friend","Add Friend"),("join_group","Join Group"),
            ("watch_video","Watch Video"),("view_story","View Story"),("marketplace","Marketplace"),
            ("random_browse","Random Browse")
        ]:
            ctk.CTkCheckBox(tasks_frame, text=label, variable=self.tasks[key]).grid(row=r, column=0, sticky="w", padx=8)
            r += 1

        # Timing
        timing = ctk.CTkFrame(sidebar)
        timing.grid(row=5, column=0, padx=12, pady=8, sticky="we")
        ctk.CTkLabel(timing, text="Thời gian", font=ctk.CTkFont(weight="bold")).grid(row=0, column=0, sticky="w", padx=8, pady=(8,0))
        self._spin_row(timing, "Delay min", self.delay_min, 1)
        self._spin_row(timing, "Delay max", self.delay_max, 2)
        self._spin_row(timing, "Jobs/account", self.jobs_per_account, 3)
        self._spin_row(timing, "Rest after", self.rest_after, 4)
        self._spin_row(timing, "Rest time", self.rest_time, 5)

        # Main area
        main = ctk.CTkFrame(self, corner_radius=12)
        main.grid(row=0, column=1, sticky="nsew", padx=(0,10), pady=10)
        main.grid_rowconfigure(2, weight=1)
        main.grid_columnconfigure(0, weight=1)
        main.grid_columnconfigure(1, weight=1)

        # Stats cards
        self.stat_labels = {}
        stat_grid = ctk.CTkFrame(main)
        stat_grid.grid(row=0, column=0, columnspan=2, sticky="we", padx=10, pady=10)
        for i, (key, text) in enumerate([
            ("total_likes","Likes"),("total_comments","Comments"),("total_reactions","Reactions"),
            ("total_follows","Follows"),("total_friends","Friends"),("total_groups","Groups"),
            ("total_videos","Videos"),("total_stories","Stories"),("total_clicks","Clicks"),
            ("total_scrolls","Scrolls"),("total_errors","Errors")
        ]):
            card = ctk.CTkFrame(stat_grid, corner_radius=8)
            card.grid(row=0, column=i, padx=4, pady=4, sticky="we")
            ctk.CTkLabel(card, text=text, font=ctk.CTkFont(size=12)).pack()
            lbl = ctk.CTkLabel(card, text="0", font=ctk.CTkFont(size=18, weight="bold"))
            lbl.pack(padx=6, pady=(0,6))
            self.stat_labels[key] = lbl
            stat_grid.grid_columnconfigure(i, weight=1)

        # Status + reactions/comments
        status_frame = ctk.CTkFrame(main)
        status_frame.grid(row=1, column=0, sticky="nsew", padx=10, pady=(0,10))
        status_frame.grid_columnconfigure(0, weight=1)
        ctk.CTkLabel(status_frame, text="Trạng thái", font=ctk.CTkFont(weight="bold")).grid(row=0, column=0, sticky="w", padx=8, pady=6)
        self.account_label = ctk.CTkLabel(status_frame, text="Account: Chưa đăng nhập")
        self.account_label.grid(row=1, column=0, sticky="w", padx=8)
        self.action_label = ctk.CTkLabel(status_frame, text="Action: Đang khởi tạo...")
        self.action_label.grid(row=2, column=0, sticky="w", padx=8)
        self.runtime_label = ctk.CTkLabel(status_frame, text="Runtime: 00:00:00")
        self.runtime_label.grid(row=3, column=0, sticky="w", padx=8)

        config2 = ctk.CTkFrame(main)
        config2.grid(row=1, column=1, sticky="nsew", padx=10, pady=(0,10))
        config2.grid_columnconfigure(0, weight=1)
        ctk.CTkLabel(config2, text="Reactions", font=ctk.CTkFont(weight="bold")).grid(row=0, column=0, sticky="w", padx=8, pady=6)
        r = 1
        for key in ["LIKE","LOVE","CARE","HAHA","WOW","SAD","ANGRY"]:
            ctk.CTkCheckBox(config2, text=key, variable=self.reaction_options[key]).grid(row=r, column=0, sticky="w", padx=8)
            r += 1
        ctk.CTkLabel(config2, text="Comments (; phân cách):", font=ctk.CTkFont()).grid(row=r, column=0, sticky="w", padx=8, pady=(8,0))
        r += 1
        self.comments_entry = ctk.CTkEntry(config2, textvariable=self.comments_text)
        self.comments_entry.grid(row=r, column=0, sticky="we", padx=8, pady=(0,8))

        # Logs
        logs_frame = ctk.CTkFrame(main)
        logs_frame.grid(row=2, column=0, columnspan=2, sticky="nsew", padx=10, pady=(0,10))
        logs_frame.grid_rowconfigure(0, weight=1)
        logs_frame.grid_columnconfigure(0, weight=1)
        ctk.CTkLabel(logs_frame, text="Logs", font=ctk.CTkFont(weight="bold")).grid(row=0, column=0, sticky="w", padx=8, pady=6)
        self.logs_text = ctk.CTkTextbox(logs_frame)
        self.logs_text.grid(row=1, column=0, sticky="nsew", padx=8, pady=(0,8))
        self.logs_text.configure(state="disabled")

        # Bottom controls
        bottom = ctk.CTkFrame(main)
        bottom.grid(row=3, column=0, columnspan=2, sticky="we", padx=10, pady=(0,10))
        self.start_btn = ctk.CTkButton(bottom, text="Start", command=self._on_start, fg_color="#1e8e3e", width=120)
        self.stop_btn = ctk.CTkButton(bottom, text="Stop", command=self._on_stop, fg_color="#7b1e1e", width=120, state="disabled")
        self.start_btn.pack(side="left", padx=6, pady=6)
        self.stop_btn.pack(side="left", padx=6, pady=6)
        self.progress = ctk.CTkProgressBar(bottom)
        self.progress.pack(fill="x", padx=6, pady=10)
        self.progress.set(0)

    def _spin_row(self, parent, label, var, row):
        frame = ctk.CTkFrame(parent, fg_color="transparent")
        frame.grid(row=row, column=0, sticky="we", padx=8, pady=2)
        ctk.CTkLabel(frame, text=label, width=110, anchor="w").pack(side="left")
        ctk.CTkEntry(frame, textvariable=var, width=60).pack(side="left", padx=6)

    def _set_cookie_text(self, cookies):
        self.cookie_text.delete("1.0", "end")
        self.cookie_text.insert("1.0", "\n".join(cookies))

    def _save_cookies(self):
        text = self.cookie_text.get("1.0", "end").strip()
        cookies = [c.strip() for c in text.splitlines() if c.strip()]
        save_cookies_to_file(cookies)
        self.cookies = cookies
        messagebox.showinfo("Cookies", f"Đã lưu {len(cookies)} cookies.")

    def _load_cookies(self):
        cookies = load_cookies_from_file()
        self.cookies = cookies
        self._set_cookie_text(cookies)
        messagebox.showinfo("Cookies", f"Đã tải {len(cookies)} cookies.")

    def _open_cookie_file(self):
        path = filedialog.askopenfilename(filetypes=[("JSON","*.json"),("All files","*.*")])
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            cookies = data.get("cookies", [])
            self.cookies = cookies
            self._set_cookie_text(cookies)
            messagebox.showinfo("Cookies", f"Đã mở {len(cookies)} cookies.")
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể mở: {e}")

    def _clear_cookies(self):
        self.cookie_text.delete("1.0", "end")
        self.cookies = []
        save_cookies_to_file(self.cookies)

    def _collect_config(self):
        tasks = {k: v.get() for k, v in self.tasks.items()}
        reactions = [k for k, v in self.reaction_options.items() if v.get()]
        comments = [c.strip() for c in self.comments_text.get().split(";") if c.strip()]
        timing = {
            "delay_min": max(0, self.delay_min.get()),
            "delay_max": max(self.delay_min.get(), self.delay_max.get()),
            "jobs_per_account": max(1, self.jobs_per_account.get()),
            "rest_after": max(1, self.rest_after.get()),
            "rest_time": max(1, self.rest_time.get()),
        }
        cookies = [c.strip() for c in self.cookie_text.get("1.0","end").splitlines() if c.strip()]
        if not reactions:
            reactions = ["LIKE"]
        return cookies, tasks, timing, reactions, (comments if comments else None)

    def _append_log_gui(self, color, msg):
        self.logs_text.configure(state="normal")
        self.logs_text.insert("end", f"{msg}\n")
        self.logs_text.see("end")
        self.logs_text.configure(state="disabled")

    def _tick_update(self):
        # update labels
        for key, lbl in self.stat_labels.items():
            lbl.configure(text=str(getattr(stats, key)))
        self.account_label.configure(text=f"Account: {stats.current_account}")
        self.action_label.configure(text=f"Action: {stats.current_action}")
        self.runtime_label.configure(text=f"Runtime: {stats.get_runtime()}")
        # render latest logs into textbox
        if stats.logs:
            last_color, last_msg = stats.logs[-1]
            # Avoid duplicate spam? We simply let it scroll; GUI log mirrors Stats
            pass
        # progress cannot be exact; we just pulse when running
        with RUN_LOCK:
            running = RUN_FLAG['running']
        if running:
            val = self.progress.get() + 0.02
            if val > 1.0:
                val = 0.0
            self.progress.set(val)
        else:
            self.progress.set(0.0)
        self.after(500, self._tick_update)

    def _on_start(self):
        with RUN_LOCK:
            if RUN_FLAG['running']:
                return
            RUN_FLAG['running'] = True
        self.start_btn.configure(state="disabled")
        self.stop_btn.configure(state="normal")
        self.logs_text.configure(state="normal")
        self.logs_text.delete("1.0", "end")
        self.logs_text.configure(state="disabled")
        stats.add_log("Bắt đầu chạy Omega Tool", "info")
        self.worker_thread = threading.Thread(target=self._run_worker, daemon=True)
        self.worker_thread.start()

    def _on_stop(self):
        with RUN_LOCK:
            RUN_FLAG['running'] = False
        stats.add_log("Yêu cầu dừng ...", "warning")
        self.stop_btn.configure(state="disabled")

    def _run_worker(self):
        try:
            cookies, tasks, timing, reactions, comments = self._collect_config()
            if not cookies:
                stats.add_log("Không có cookies! Dừng.", "error")
                self._after_stop()
                return

            # reset some runtime labels
            stats.start_time = datetime.now()

            # chạy vòng tài khoản
            for cookie in list(cookies):
                with RUN_LOCK:
                    if not RUN_FLAG['running']:
                        break
                fb = FacebookProMax(cookie)
                if not fb.setup_browser():
                    continue
                if not fb.add_cookies():
                    fb.close()
                    continue
                if not fb.check_login():
                    stats.add_log("Cookie hết hạn, bỏ qua", "warning")
                    fb.close()
                    continue

                # chạy jobs
                job_count = 0
                enabled_tasks = [k for k, v in tasks.items() if v]
                if not enabled_tasks:
                    stats.add_log("Không có task nào bật!", "error")
                    fb.close()
                    break

                while job_count < timing['jobs_per_account']:
                    with RUN_LOCK:
                        if not RUN_FLAG['running']:
                            break
                    try:
                        task = random.choice(enabled_tasks)
                        result = False
                        if task == 'like':
                            result = fb.like_posts(1)
                        elif task == 'reaction':
                            result = fb.reaction_posts(random.choice(reactions), 1)
                        elif task == 'comment':
                            result = fb.comment_posts(comments, 1)
                        elif task == 'follow':
                            result = fb.follow_users(1)
                        elif task == 'add_friend':
                            result = fb.add_friends(1)
                        elif task == 'join_group':
                            result = fb.join_groups(count=1)
                        elif task == 'watch_video':
                            result = fb.watch_videos(random.randint(15, 30))
                        elif task == 'view_story':
                            result = fb.view_stories(random.randint(3, 5))
                        elif task == 'marketplace':
                            result = fb.browse_marketplace(random.randint(15, 25))
                        elif task == 'random_browse':
                            result = fb.random_browse()

                        if result:
                            job_count += 1
                        else:
                            stats.total_errors += 1

                        # nghỉ
                        if job_count > 0 and job_count % timing['rest_after'] == 0:
                            stats.current_action = f"Nghỉ {timing['rest_time']}s..."
                            for i in range(timing['rest_time']):
                                with RUN_LOCK:
                                    if not RUN_FLAG['running']:
                                        break
                                stats.current_action = f"Nghỉ... {timing['rest_time'] - i}s"
                                time.sleep(1)
                        else:
                            delay = random.uniform(timing['delay_min'], timing['delay_max'])
                            stats.current_action = f"Chờ {delay:.1f}s..."
                            slept = 0.0
                            while slept < delay:
                                with RUN_LOCK:
                                    if not RUN_FLAG['running']:
                                        break
                                time.sleep(0.2)
                                slept += 0.2
                    except Exception as e:
                        stats.add_log(f"Lỗi: {str(e)[:35]}", "error")
                        stats.total_errors += 1

                stats.add_log(f"Xong {job_count} jobs - {fb.name}", "success")
                fb.close()
                with RUN_LOCK:
                    if not RUN_FLAG['running']:
                        break
                # đổi account nghỉ 5s
                for _ in range(25):
                    with RUN_LOCK:
                        if not RUN_FLAG['running']:
                            break
                    time.sleep(0.2)

        finally:
            self._after_stop()

    def _after_stop(self):
        with RUN_LOCK:
            RUN_FLAG['running'] = False
        self.start_btn.configure(state="normal")
        self.stop_btn.configure(state="disabled")
        stats.add_log("Đã dừng.", "warning")


def configure_tasks():
    """Cấu hình các tác vụ"""
    console.print()
    console.print(Panel(
        "[bold white]Chọn các tác vụ muốn thực hiện (y/n)[/]",
        title="[bold magenta]⚙️ CẤU HÌNH TÁC VỤ[/]",
        border_style="magenta"
    ))
    console.print()
    
    tasks = {}
    
    task_list = [
        ("like", "👍 Like bài viết", "green"),
        ("reaction", "❤️ Thả cảm xúc", "red"),
        ("comment", "💬 Comment bài viết", "blue"),
        ("follow", "👥 Theo dõi người dùng", "cyan"),
        ("add_friend", "🤝 Gửi lời mời kết bạn", "yellow"),
        ("join_group", "👨‍👩‍👧‍👦 Tham gia nhóm", "magenta"),
        ("watch_video", "📺 Xem video Watch", "blue"),
        ("view_story", "📖 Xem Stories", "cyan"),
        ("marketplace", "🛒 Lướt Marketplace", "green"),
        ("random_browse", "🌐 Lướt ngẫu nhiên", "white"),
    ]
    
    for key, name, color in task_list:
        choice = input_styled(f"{name} (y/n)", color).lower()
        tasks[key] = choice == 'y'
    
    return tasks


def configure_comments():
    """Cấu hình nội dung comment"""
    console.print()
    console.print("[bold cyan]📝 Nhập nội dung comment (Enter để dùng mặc định):[/]")
    console.print()
    
    comments = []
    i = 1
    while True:
        cmt = input_styled(f"Comment #{i}", "blue")
        if cmt == "":
            break
        comments.append(cmt)
        i += 1
    
    return comments if comments else None


def configure_reactions():
    """Chọn loại cảm xúc"""
    console.print()
    console.print(Panel(
        "[1] 👍 Like    [2] ❤️ Love    [3] 🤗 Care    [4] 😆 Haha\n"
        "[5] 😮 Wow     [6] 😢 Sad     [7] 😠 Angry\n\n"
        "[dim]Có thể chọn nhiều: VD: 1234[/]",
        title="[bold red]❤️ CHỌN CẢM XÚC[/]",
        border_style="red"
    ))
    console.print()
    
    choice = input_styled("Chọn loại cảm xúc", "red")
    
    reaction_map = {
        "1": "LIKE", "2": "LOVE", "3": "CARE", "4": "HAHA",
        "5": "WOW", "6": "SAD", "7": "ANGRY"
    }
    
    reactions = [reaction_map[c] for c in choice if c in reaction_map]
    return reactions if reactions else ["LIKE"]


def configure_timing():
    """Cấu hình thời gian"""
    console.print()
    console.print(Panel(
        "[bold white]Cấu hình thời gian và chống block[/]",
        title="[bold yellow]⏱️ CẤU HÌNH THỜI GIAN[/]",
        border_style="yellow"
    ))
    console.print()
    
    try:
        delay_min = int(input_styled("Delay tối thiểu (giây)", "yellow") or "3")
        delay_max = int(input_styled("Delay tối đa (giây)", "yellow") or "8")
        jobs_per_account = int(input_styled("Số nhiệm vụ mỗi tài khoản", "yellow") or "20")
        rest_after = int(input_styled("Nghỉ sau bao nhiêu nhiệm vụ", "yellow") or "5")
        rest_time = int(input_styled("Thời gian nghỉ (giây)", "yellow") or "30")
    except:
        delay_min, delay_max = 3, 8
        jobs_per_account = 20
        rest_after, rest_time = 5, 30
    
    return {
        'delay_min': delay_min,
        'delay_max': delay_max,
        'jobs_per_account': jobs_per_account,
        'rest_after': rest_after,
        'rest_time': rest_time
    }


def run_with_dashboard(fb, tasks, timing, reactions, comments):
    """Chạy tool với dashboard real-time - ĐÃ SỬA"""
    
    job_count = 0
    enabled_tasks = [k for k, v in tasks.items() if v]
    
    if not enabled_tasks:
        stats.add_log("Không có task nào được bật!", "error")
        return 0
    
    # Sử dụng Live với dashboard đã sửa
    with Live(create_dashboard(), refresh_per_second=2, console=console, screen=False) as live:
        while job_count < timing['jobs_per_account']:
            try:
                task = random.choice(enabled_tasks)
                result = False
                
                if task == 'like':
                    result = fb.like_posts(1)
                elif task == 'reaction':
                    result = fb.reaction_posts(random.choice(reactions), 1)
                elif task == 'comment':
                    result = fb.comment_posts(comments, 1)
                elif task == 'follow':
                    result = fb.follow_users(1)
                elif task == 'add_friend':
                    result = fb.add_friends(1)
                elif task == 'join_group':
                    result = fb.join_groups(count=1)
                elif task == 'watch_video':
                    result = fb.watch_videos(random.randint(15, 30))
                elif task == 'view_story':
                    result = fb.view_stories(random.randint(3, 5))
                elif task == 'marketplace':
                    result = fb.browse_marketplace(random.randint(15, 25))
                elif task == 'random_browse':
                    result = fb.random_browse()
                
                if result:
                    job_count += 1
                else:
                    stats.total_errors += 1
                
                # Update dashboard
                live.update(create_dashboard())
                
                # Rest
                if job_count > 0 and job_count % timing['rest_after'] == 0:
                    stats.current_action = f"💤 Nghỉ {timing['rest_time']}s..."
                    stats.add_log(f"Nghỉ ngơi {timing['rest_time']}s", "info")
                    
                    for i in range(timing['rest_time']):
                        stats.current_action = f"💤 Nghỉ... {timing['rest_time'] - i}s"
                        live.update(create_dashboard())
                        time.sleep(1)
                else:
                    delay = random.uniform(timing['delay_min'], timing['delay_max'])
                    stats.current_action = f"⏳ Chờ {delay:.1f}s..."
                    time.sleep(delay)
                    live.update(create_dashboard())
                
            except KeyboardInterrupt:
                stats.add_log("Dừng theo yêu cầu", "warning")
                break
            except Exception as e:
                stats.add_log(f"Lỗi: {str(e)[:35]}", "error")
                stats.total_errors += 1
    
    return job_count


def main():
    """Khởi động GUI Omega Tool"""
    try:
        app = OmegaApp()
        app.mainloop()
    except Exception as e:
        console.print(f"\n[red]❌ Lỗi GUI: {e}[/]")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        console.print("\n[yellow]👋 Tạm biệt![/]")
    except Exception as e:
        console.print(f"\n[red]❌ Lỗi: {e}[/]")