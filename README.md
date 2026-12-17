# Concatenation theory

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Zulip : Topic](https://img.shields.io/badge/Zulip-Topic-%237E57C2.svg?logo=zulip&logoColor=white)](https://leanprover.zulipchat.com/#narrow/channel/113488-general/topic/Tutorial.3A.20Getting.20Started.20with.20Blueprint-Driven.20Projects)
[![YouTube : Tutorial](https://img.shields.io/badge/YouTube-Tutorial-%23FF0000.svg?logo=youtube&logoColor=white)](https://youtu.be/KyuyTsLgkMY)

This repository studies concatenation theory in Lean 4. Fix a base `b`, a unary
operation `$`, and a commutative associative binary operation `∗`. A block-string
solves the equation

```text
a_k$ ∗ … ∗ a_0$  =  a_k || … || a_0
```

The left side depends only on the multiset of block values. The right side is the
ordered place value of the concatenated digits. The theory asks two questions:

- **Membership.** Which numbers lie in the set `S($, ∗, b)` of values that admit
  at least one block partition satisfying the equation?
- **Placement.** For a member, what does the ordered witness force: where the
  largest block sits, whether the partition is unique, and whether it comes from
  a named construction?

The general equation is `Concatenation.Problem` in
[`Project/Generalization/Concatenation/Basic.lean`](Project/Generalization/Concatenation/Basic.lean).
[`Project/Generalization`](Project/Generalization) defines sets from those general
properties. [`Project/Workspace`](Project/Workspace) holds proofs about a specific
instance, bound, or named class.

## The factorial-addition instance

[OEIS A182478](https://oeis.org/A182478) is `S(factorial, +, 10)`.
`factorialAddition_membership` proves that this membership set equals `A182478.seq`.
For example, `145` belongs because

```text
145 = 1! + 4! + 5!
```

with the one-digit blocks `[1]`, `[4]`, and `[5]`. Membership is the predicate
`A182478.IsMember` in
[`Project/Workspace/Common/Membership.lean`](Project/Workspace/Common/Membership.lean).
A block is a nonempty list of decimal digits, and internal leading zeros are allowed.
Ordinary factorions, listed as [OEIS A014080](https://oeis.org/A014080), are the
subsequence whose witnessing blocks are single digits.

Membership of the recorded examples `1`, `2`, `145`, `40585`, and `6402374184741226`
is proved from explicit truncations. The library is named `Project`. The toolchain is
Lean `v4.33.1`, and Mathlib is pinned at `v4.33.1`.

`infiniteSequence` proves that this membership set is infinite. The current goal for
the instance is a characterization of the constructions that generate its members,
including which infinite constructions remain after the Bushuev family is excluded.
That interface lives in
[`Project/Generalization/BlockFactorion`](Project/Generalization/BlockFactorion).

## Main discoveries

The statements below are proved in Lean unless they are marked as open.

### Infinitude and the Bushuev construction

`finite_or_infinite` records that the set of members is finite or infinite.

The Bushuev construction, from Lev Bushuev, *Extended Factorions Near Every
Sufficiently Large Factorial*, places a large value `m` as the trailing block of a
member near `m!`. The other blocks of that witness have length at most two.
`bushuevMembers_infinite` proves that this family is infinite. Every Bushuev member
is trailing-largest, by `bushuevMembers_subset_trailing`. The same witnesses give
`not_trailingLargestFinite` and `not_trailingValueBounded`: the trailing-largest
class is infinite, and trailing-largest witnesses have unbounded trailing values.

The later construction for signed integer radices places the correction in a
prescribed residue class. `residueClass_seq_infinite` proves that every residue
class modulo every positive integer contains infinitely many members of
`A182478.seq`. `lastDigitClass_seq_infinite` proves that every last-digit class of
`seq` is infinite. Those decimal witnesses belong to `BushuevMembers` and
`TrailingLargestMembers`. For every integer radix with absolute value at least
`2`, `signed_residue_classes_infinite` proves the same residue-class infinitude
for the corresponding radix factorions.

### Named constructions and finiteness status

| Construction | Role | Status |
| --- | --- | --- |
| Factorion | One-digit blocks | Finite |
| Single-block | The whole digit string as one block | Finite; the members are `1` and `2` |
| Small-value | A witness whose block values are all at most `9` | Finite |
| Trailing-largest | A witness whose trailing block has maximal factorial | Infinite, because it contains the Bushuev family |
| Leading-largest | A witness whose leading block has maximal factorial | Finiteness remains open, and reduces to a bound on the leading block value |
| Middle-pivot | A witness with an interior largest block | Named; infinitude remains open |
| Centered-pivot | A middle-pivot witness with equally many blocks on each side | Named; `6402374184741226` is the recorded example |
| Palindromic | Members whose decimal digits form a palindrome | Named; `PalindromicMembersFinite` remains open |
| Bidirectional pivot | Placement by leading intervals, trailing congruences, and the pivot equation | Applies to every member; a general distribution rule remains open |
| Bushuev | Trailing placement of `m` near `m!` | Infinite |

After Bushuev members are excluded, the remaining candidates are leading-largest
members, trailing-largest members, middle-pivot members outside both edge classes,
palindromic members, and centered-pivot members, each taken outside the Bushuev
family. None of those remainders is claimed finite or infinite. A remaining member
may still belong to more than one of those constructions.

### Structural results used by the classification

Members outside both edge classes have a middle-pivot witness. A middle-pivot
witness has a pivot-tree step. The pivot tree of `40585` does not branch at the
root. The number `6402374184741226` is a centered pivot whose tree branches.

Each fixed leading-value slice of the leading-largest class is finite, and each
fixed trailing-value slice of the trailing-largest class is finite.

Values less than `5` control the last digit. A block of value at least `5`
contributes `0` to the last digit, so a nonzero last digit requires a block of
value less than `5`. Finiteness of every last-digit class implies finiteness of
the category.

A lower bound on every block value forces the corresponding factorial divisibility
of the member. Factorial ranking recovers dominated multiplicities and digit cost,
and leaves the digit positions free.

Two-block palindromic members are empty, including the two-block palindromic
leading-largest members. There is no two-digit palindromic member. Palindromic
members of each fixed digit length are finite. Palindromic members are finite if
only finitely many block counts occur and each occurring class is finite.
`PalindromicMembersFinite` remains open.

The last digit of a Bushuev witness equals the last digit of its parameter. A
palindromic Bushuev witness therefore has parameter not ending in `0`. Whether
any Bushuev member is a palindrome remains open.

Combination facts now proved include an even last digit when every block value is
at least `2`, an odd count of blocks of value `0` or `1` for an odd member, and a
palindromic leading-smallest value of at most `4`.

### Open questions

The remaining work includes:

- coverage of every member by the named constructions
- finiteness or infiniteness of the remainders after Bushuev exclusion
- `LeadingValueBounded` and `LeadingLargestFinite`
- `PalindromicMembersFinite`
- `LargeRemainderMiddleBandTight`

The middle-band modules under
[`Project/Workspace/LeadingLargest/MiddleBandTight/`](Project/Workspace/LeadingLargest/MiddleBandTight)
are currently left out of the project build.

## Repository map

- [`Project/Generalization`](Project/Generalization) defines concatenation problems
  and the sets that follow from their general properties. The factorial-addition
  constructions live in
  [`Project/Generalization/BlockFactorion`](Project/Generalization/BlockFactorion).
- [`Project/Workspace`](Project/Workspace) holds specific proofs: decimal bounds,
  palindromes, pivots, and the signed-radix constructions.
- [`Research`](Research) stores session notes, area indexes, and idea files.
  Start from [`Research/index.md`](Research/index.md).
- [`Project/Mathlib`](Project/Mathlib) is reserved for declarations missing from the
  current Mathlib.

The project is released under the [Apache License 2.0](LICENSE). Contribution notes
are in [`CONTRIBUTING.md`](CONTRIBUTING.md), and the code of conduct is in
[`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md).

## Install Lean 4

Ensure that you have a functioning Lean 4 installation. If you do not, please follow
the [Lean installation guide](https://leanprover-community.github.io/get_started.html).

## Develop in a container

This repository includes a Dev Container with Lean 4, Lake, Mathlib cache support,
Python, Graphviz, and TeX Live.

1. Install [Docker](https://docs.docker.com/get-docker/) and the Dev Containers extension.
2. Open this folder in VS Code or Cursor.
3. Run **Dev Containers: Reopen in Container**.

The image build installs the toolchain from `lean-toolchain`. The first start downloads
the Mathlib cache and builds `Project`. See [`.devcontainer/README.md`](.devcontainer/README.md) for details.

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/crazyjackel/lean-4-webgoat-guy-conjecture)

## Common commands

Install [`just`](https://github.com/casey/just), then run recipes from the repository root:

```bash
just setup
just build
just check
just --list
```

## Use this Template

To create a new repository using this template, ensure you are on the correct repository page
([LeanProject](https://github.com/leanprover-community/LeanProject)) and then follow these steps:

1. Click the **Use this template** button located at the top right of the repository page.
2. Click the **Create a new repository** button.
3. Select the account or organization where you want to create it, choose a name for the new
repository, and click the **Create repository** button.

## Clone this Repository

To clone this repository to your local machine, please refer to the relevant section of the
GitHub documentation [here](https://docs.github.com/en/repositories/creating-and-managing-repositories/cloning-a-repository).

## Customize this Template

To tailor this template to your specific project, follow these steps:

1. If you don't have a Python environment, you can install one by following the instructions in the
[Python installation guide](https://www.python.org/downloads/).
1. Verify your Python installation by running:
    ```bash
    python3 --version
    ```
1. Verify your Pip installation by running:
    ```bash
    pip3 --version
    ```
1. Ensure your terminal is in the project directory by running the following command:
    ```bash
    cd path/to/your/project
    ```
1.	Execute the customization script by running:
    ```bash
    scripts/customize_template.py NewProject
    ```
    where `NewProject` must be replaced by the name of your project.

The script [`customize_template.py`](scripts/customize_template.py) will automatically rename the
project folder and update the necessary files and configurations to match the new project name.

## Configure GitHub Pages

To set up GitHub Pages for your repository, follow these steps:

1. Go to the **Settings** tab of your repository.
2. In the left sidebar, click on the **Pages** section.
3. In the **Source** dropdown, select `GitHub Actions`.

One workflow deploys the site. Which one depends on your project:

- Projects with a blueprint deploy the site from the workflow that `leanblueprint new` creates.
  Follow the [Blueprint](#blueprint) section below. Its
  [step 4](#4-add-the-upstreaming-dashboard-to-the-blueprint-workflow) adds the upstreaming
  dashboard to that workflow.
- Projects without a blueprint deploy the site from
  [`deploy-pages.yml`](.github/workflows/deploy-pages.yml). This workflow builds the Jekyll site in
  [`website`](website), runs the
  [`upstreaming-dashboard-action`](https://github.com/leanprover-community/upstreaming-dashboard-action),
  and deploys the result to GitHub Pages. It is disabled by default. To enable it, follow the
  instructions in the comments at the top of the file.

## Repository Layout

The repository is organized as follows (listing the main folders and files):

- [`.github`](.github) contains GitHub-specific configuration files and workflows.
    - [`workflows`](.github/workflows) contains GitHub Actions workflow files.
        - [`build-project.yml`](.github/workflows/build-project.yml) defines the workflow for building
        the Lean project on pushes, pull requests, and manual triggers. This is a minimalistic build
        workflow which is not necessary if you decide to generate a blueprint (see instructions below)
        and can be manually disabled by clicking on the **Actions** tab, selecting **Build Project**
        in the left sidebar, then clicking the horizontal triple dots (⋯) on the right,
        and choosing **Disable workflow**.
        - [`deploy-pages.yml`](.github/workflows/deploy-pages.yml) defines the workflow for building
        and deploying a GitHub Pages site with the upstreaming dashboard, for projects without a
        blueprint. It is disabled by default (see **Configure GitHub Pages** above).
        - [`create-release.yml`](.github/workflows/create-release.yml): defines the workflow for creating a new Git tag and GitHub release when the `lean-toolchain` file is updated in the `main` branch. Ensure the following settings are configured under **Settings > Actions > General > Workflow permissions**: "Read and write permissions" and "Allow GitHub Actions to create and approve pull requests".
        - [`update.yml`](.github/workflows/update.yml) is the dependency
        update workflow to be triggered manually by default. [It's not documented yet, but it will be soon.]
    - [`dependabot.yml`](.github/dependabot.yml) is the configuration file to automate CI dependency updates.
- [`.vscode`](.vscode) contains Visual Studio Code configuration files
    - [`extensions.json`](.vscode/extensions.json) recommends VS Code extensions for the project.
    - [`settings.json`](.vscode/settings.json) defines the project-specific settings for VS Code.
- [`Project`](Project) contains the Lean code files.
    - [`Generalization`](Project/Generalization) defines concatenation problems and the sets that follow from them. [`BlockFactorion`](Project/Generalization/BlockFactorion) is the factorial-addition instance.
    - [`Workspace`](Project/Workspace) holds proofs about a specific instance, bound, or named class.
    - [`Workspace`](Project/Workspace) contains the common facts and the class-specific proofs.
    - [`Mathlib`](Project/Mathlib) should contain `.lean` files with declarations missing from the
    current version of Mathlib.
    - [`Example.lean`](Project/Example.lean) is a sample Lean file.
- [`Research`](Research) contains the session notes, area indexes, and idea files.
- [`scripts`](scripts) contains scripts to update Mathlib ensuring that the latest version is
fetched and integrated into the development environment.
- [`website`](website) contains the Jekyll files for the GitHub Pages homepage of projects without
a blueprint, which displays the upstreaming dashboard. Projects with a blueprint use `home_page`
instead (see the Blueprint section below).
- [`.gitignore`](.gitignore) specifies files and folders to be ignored by Git.
and environment.
- [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) should contain the code of conduct for the project.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) should provide the guidelines for contributing to the
project.
- [`lakefile.toml`](lakefile.toml) is the configuration file for the Lake build system used in
Lean projects.
- [`lean-toolchain`](lean-toolchain) specifies the Lean version and toolchain used for the project.

## Blueprint

### 0. Selected Collaborative Projects

- [Fermat's Last Theorem for Exponent 3](https://pitmonticone.github.io/FLT3/) by Riccardo Brasca et al.
- [Polynomial Freiman-Ruzsa Conjecture](https://github.com/teorth/pfr) by Terence Tao et al.
- [Fermat's Last Theorem](https://imperialcollegelondon.github.io/FLT/) by Kevin Buzzard et al.
- [Carleson Operators on Doubling Metric Measure Spaces](http://florisvandoorn.com/carleson/) by Floris van Doorn et al.
- [Bonn Collaborative Formalization Seminar Series in Analysis](https://github.com/fpvandoorn/BonnAnalysis) by Floris van Doorn et al.
- [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) by Alex Kontorovich et al.
- [Infinity Cosmos](https://github.com/emilyriehl/infinity-cosmos) by Emily Riehl et al.
- [Analytic Number Theory Exponent Database](https://github.com/teorth/expdb) by Terence Tao et al.
- [Groupoid Model of Homotopy Type Theory](https://github.com/sinhp/GroupoidModelofHoTTinLean4) by Sina Hazratpour et al.
- [Equational Theories](https://github.com/teorth/equational_theories) by Terence Tao et al.
- [Sphere Packing in 8 Dimensions](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) by Maryna Viazovska et al.

For more examples of completed and ongoing Lean projects and libraries, please
see the [Lean Reservoir](https://reservoir.lean-lang.org).

### 1. Install Dependencies

To install the necessary dependencies, follow the instructions in the
[PyGraphViz installation guide](https://pygraphviz.github.io/documentation/stable/install.html).

### 2. Install LeanBlueprint Package

Assuming you have a properly configured Python environment, install LeanBlueprint by running:

```bash
pip install leanblueprint
```

If you have an existing installation of LeanBlueprint, you can upgrade to the latest version by
running:

```bash
pip install -U leanblueprint
```

### 3. Configure Blueprint

To set up the blueprint for your project, run:

```bash
leanblueprint new
```

Then, follow the prompts and answer the questions as you like, except for a few specific
questions which should be answered as indicated below to ensure compatibility with this template.

Respond affirmatively with `y` to the following prompt:

```console
Proceed with blueprint creation? [y/n]
```

Respond affirmatively with `y` to the following prompt:

```console
Modify lakefile and lake-manifest to allow checking declarations exist? [y/n] (y)
```

Respond negatively with `n` to the following prompt:

```console
Modify lakefile and lake-manifest to allow building the documentation? [y/n] (y):
```

If you want to generate a Jekyll-based home page for the project, respond
affirmatively with `y` to the following prompt:

```console
Do you want to create a home page for the project, with links to the blueprint, the API documentation and the repository? [y/n]:
```

Respond affirmatively with `y` to the following prompt:

```console
Configure continuous integration to compile blueprint? [y/n] (y):
```

For more details about the LeanBlueprint package and its commands, please refer to its
[documentation](https://github.com/PatrickMassot/leanblueprint/tree/master#starting-a-blueprint).

### 4. Add the Upstreaming Dashboard to the Blueprint Workflow

`leanblueprint new` creates the workflow `.github/workflows/blueprint.yml`. This workflow builds
the blueprint, the API documentation and the home page in `home_page`, and deploys them to
GitHub Pages. To show the
[upstreaming dashboard](https://github.com/leanprover-community/upstreaming-dashboard-action)
on that site:

1. Add this step to `.github/workflows/blueprint.yml`, before the step
   `Compile blueprint and documentation`, where `Project` must be replaced by the name of your project:

   ```yaml
      - name: Generate upstream dashboard snippets
        uses: leanprover-community/upstreaming-dashboard-action@cdeaeff56d9531a75a19e8b9106def00c588c688 # main as of 2026-10-12
        with:
          website-directory: home_page
          project-name: Project
          branch-name: ${{ github.event.repository.default_branch }}
   ```

2. Add the dashboard to the home page. For example, add this line at the end of `home_page/index.md`:

   ```
   {% include _upstreaming_dashboard/dashboard.md %}
   ```

   See the action's [README](https://github.com/leanprover-community/upstreaming-dashboard-action#generated-files)
   for customization options.

3. Delete `.github/workflows/deploy-pages.yml` and the `website` folder, if you have not done so
   already. Your project should not use them.

Do not enable `deploy-pages.yml` in a project with a blueprint. Two workflows that each deploy the
whole site overwrite each other.

After these steps, commit and push, then wait for the workflow **Compile blueprint** to finish.
You can keep track of the progress in the **Actions** tab of your repository.

## Selected Projects Using this Template

If you have used this template to create your own Lean project and would like to share it with the community, please consider opening a [PR](https://github.com/leanprover-community/LeanProject/pulls) to add your project to this list:

- [Infinity Cosmos](https://github.com/emilyriehl/infinity-cosmos) by Emily Riehl et al.
- [Analytic Number Theory Exponent Database](https://github.com/teorth/expdb) by Terence Tao et al.
- [Equational Theories](https://github.com/teorth/equational_theories) by Terence Tao et al.
- [Groupoid Model of Homotopy Type Theory](https://github.com/sinhp/GroupoidModelofHoTTinLean4) by Sina Hazratpour et al.
- [Soundness of FRI](https://github.com/BoltonBailey/FRISoundness) by Bolton Bailey et al.
- [Weil's Converse Theorem](https://github.com/CBirkbeck/WeilConverse) by Chris Birkbeck et al.
- [Proofs from THE BOOK](https://github.com/mo271/FormalBook) by Moritz Firsching et al.
- [Automata Theory](https://github.com/shetzl/autth) by Stefan Hetzl et al.
- [Dirichlet Nonvanishing](https://github.com/CBirkbeck/DirichletNonvanishing) by Chris Birkbeck et al.
- [Seymour's Decomposition Theorem](https://github.com/Ivan-Sergeyev/seymour) by Ivan Sergeyev et al.
- [Spectral Theorem](https://github.com/oliver-butterley/SpectralThm) by Oliver Butterley and Yoh Tanimoto.
- [NeuralNetworks](https://github.com/or4nge19/NeuralNetworks) by Matteo Cipollina.
- [ABC Exceptions](https://github.com/b-mehta/ABC-Exceptions) by Bhavik Mehta et al.
- [Sphere Packing in 8 Dimensions](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) by Maryna Viazovska et al.
- [LeanBridge](https://github.com/CBirkbeck/LeanBridge) by Chris Birkbeck et al.
