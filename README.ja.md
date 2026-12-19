# Melissen予想（4円）のLean 4形式証明

[English](README.md) · **日本語**

**Melissen予想（Melissen's conjecture）** は、面積最大化版の **マルファッティ問題（Malfatti problem）** において、「配置可能な最大の円を1つずつ順に置いていく貪欲法によって、指定した個数の円の面積和が常に最大になる」という予想です。このリポジトリでは、円が4個の場合（ $n = 4$ ）について、実際の逐次貪欲法が Bence Hervay 氏による既知の上界に達することを Lean 4 で形式証明しています。

本証明では、任意の非退化なユークリッド三角形を対象とします。円が1つもない状態から始め、残りの領域に配置可能な円のうち、半径が最大のものを1個ずつ選んで置いていきます。各円は内部を含む円板であり、正の半径を持って三角形内に収まるものとします（円同士や円と三角形の辺が接することは許されますが、内部が重なることは許されません）。**この設定のもとで、最大半径の円が複数ある場合でも、どの選択からでも4個目まで配置を続けることができ、最終的に得られる4個の円の面積和は常に最大になります。**

![正三角形の中央に半径1の内接円1。その周りの3つの頂点側に、半径1/3の円2・3・4が1個ずつある。](docs/figures/greedy-four-equilateral.svg)

*正三角形における配置例。最初に内接円（1）を置いたあと、3つの頂点側に置ける最大の円はすべて同じ半径になる。図の2・3・4は、その中から選び得る順序の一例である。*

## この形式化で示したこと

4個の円をどのように配置しても超えられない面積の上界には、[Bence Hervay 氏の形式証明](https://github.com/bence-hervay/malfatti/tree/30eb1dcb9c8e720dac16f857a967b0f4d967ed0)を利用しています。この上界は、各頂点側に連なる円の列（コーナーチェーン）によって達成される最良の値として与えられます。

本リポジトリでは、**残りの領域全体から毎回最大の円を選ぶ** 実際の逐次貪欲法が、同率の選択をすべて考慮したうえで4個目まで継続でき、上述の上界に一致することを Lean 4 で示しました。なお、Hervay 氏は両者の関係について[固定版の資料で紙上の議論として説明](https://github.com/bence-hervay/malfatti/blob/30eb1dcb9c8e720dac16f857a967b0f4d967ed0/lean/README.md#L65-L73)しています。本プロジェクトは4円の場合の数学的結果そのものの初出を主張するものではなく、円が5個以上（ $n \ge 5$ ）の場合の最適性も対象外です。

## 証明を読む

| ファイル | 内容 |
| --- | --- |
| [Proof/Statement.lean](Proof/Statement.lean) | ユークリッド平面での定義と命題。配置可能性、円の選択、最適性に、辺や他の円との接触を仮定しません。 |
| [MelissenFour.lean](MelissenFour.lean) | 入口と、追加の仮定を引数に取らない定理 `MelissenStatement.melissen_four_totalStrong_verified`。 |
| [Proof/G4FourthStep.lean](Proof/G4FourthStep.lean) | 実際の逐次法の4個目を幾何的な2ケースに分けて扱い、配置を続けられることを示します。 |
| [Proof/G4FourValue.lean](Proof/G4FourValue.lean)・[Proof/G4HervayValue.lean](Proof/G4HervayValue.lean) | 同率の選択を含むすべての実行が、上流の最良値に一致することを示します。 |
| [Audit.lean](Audit.lean) | 配置と最適性の条件を別の形でも明示し、許可していない公理への依存を Lean 自身で検出します。 |

さらに詳しくは、[定理の説明](docs/STATEMENT.md)と[証明の構成・出典](docs/PROOF.md)を参照してください（英語）。

## ビルドと検証

必要なものは Git、Python 3、Bash、公式の Lean **4.34.1** です。Linux または WSL では、リポジトリの `lean-toolchain` と [elan](https://github.com/leanprover/elan) を使うか、[公式配布版](https://github.com/leanprover/lean4/releases/tag/v4.34.1)の `bin` を `PATH` の先頭に置きます。リポジトリのルートで実行してください。

```sh
lean --version
bash scripts/check.sh
```

このスクリプトは `lake-manifest.json` を更新せず、固定した10件の依存を照合します。その後、対応する mathlib の公式キャッシュを取得し、上流の定理、このリポジトリの定理、独立した監査をビルドします。初回は依存の取得と上流証明の検査に時間がかかる場合があります。再現時に `lake update` は実行しないでください。

mathlib もキャッシュを使わずソースからビルドする場合は、新しい作業コピーで `MELISSEN_MATHLIB_CACHE=0 bash scripts/check.sh` を実行します。この方法は時間とディスク容量を多く使います。このプロジェクトで検証済みなのは、公式キャッシュを使う構成です。

上流の定理と統合定理が依存する公理は、Lean の標準公理 `propext`、`Classical.choice`、`Quot.sound` のみです。監査は `sorryAx` やその他の追加公理があれば失敗します。

## 著者・出典・ライセンス

このソフトウェアの著者は Yuki Shimmen です。研究方針と進め方を決めました。生成AIは議論の検討、形式化、コードとテストの作成、および別系統でのレビューを支援しました。Lean とエージェントによる検査は、人が証明の全工程を独立に手で検証したことを意味しません。詳細は [クレジットとAI利用の開示](CREDITS.md)を参照してください。

このリポジトリの独自部分は [Apache-2.0](LICENSE) です。Hervay の上流定理は固定版の依存として読み込み、上流や他の依存には[それぞれのライセンスと出典](THIRD_PARTY.md)があります。この形式化の引用情報は [CITATION.cff](CITATION.cff) にあります。
