# Distill Personal Reader

Minimalist, zero-API-key technical, research, and Sri Lanka ecosystem reader styled after `distill.pub`, featuring Light & Dark themes, customizable categories (`categories.json`), and a persistent bottom Read archive.

## Daily Cloud Refresh
Updated automatically every morning at `05:45 SLST` (`00:15 UTC`) via `.github/workflows/daily_distill.yml` and deployed to GitHub Pages.

## Local Usage
```bash
python newsfeed.py --force
python newsfeed.py --serve --port 8765
```
