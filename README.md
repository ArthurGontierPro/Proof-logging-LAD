# LAD2025, a Constraint-Based Solver for the Subgraph Isomorphism Problem

LAD is a program (in C) for solving the subgraph isomorphism problem, the goal of which is to decide if there exists a copy of a pattern graph in a target graph. It is distributed under the [CeCILL-B FREE SOFTWARE LICENSE](http://www.cecill.info/licences/Licence_CeCILL-B_V1-en.html).

## Reference

Christine Solnon: LAD2025, a Constraint-Based Solver for the Subgraph Isomorphism Problem, Artificial Intelligence, 352:104474, March 2026

[Paper](https://hal.science/hal-05464475/file/main.pdf)  [ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0004370210000718?via%3Dihub)

## Content

* [Create](https://docs.gitlab.com/user/project/repository/web_editor/#create-a-file) or [upload](https://docs.gitlab.com/user/project/repository/web_editor/#upload-a-file) files
* [Add files using the command line](https://docs.gitlab.com/topics/git/add_files/#add-files-to-a-git-repository) or push an existing Git repository with the following command:

```
cd existing_repo
git remote add origin https://gitlab.inria.fr/csolnon/lad.git
git branch -M main
git push -uf origin main
```

## Usage

  -p FILE  Input pattern graph (mandatory)
  -t FILE  Input target graph (mandatory)
  -s INT   Set time limit in seconds; default=100
  -a       Search for all solutions; default=stop at first solution
  -f INT   Level of filtering (0=LAD; 1=FC; 2=adaptive); default=2
  -c INT   Level of clique filtering (0=no filtering; i=filtering wrt cliques of order i+2); default=4
  -l INT   Limit on the number of failures before restarting; default=10
  -r FLOAT Ratio used to increase the limit after each restart; default=1.1
  -v       Print solutions
  -vv      Be verbose


## Graph format

Pattern and target graphs should be defined in two text files. The format of these files is defined as follows:
- The first line only contains the number n of vertices.
- Each following line gives, for each vertex i, the number of successors of i followed by the list of successors of i.
- Nodes must be numbered from 0 and, if there is an edge from i to j and an edge from j to i, then j must be a successor of i and i must be a successor of j.

For example, the adjacency matrix of the graph defined in file 'pattern.txt' is:
   0  1  2  3  4
0: 0  0  0  0  1
1: 1  0  1  0  0
2: 0  0  0  1  0
3: 0  0  0  0  1
4: 0  1  0  0  0

## Authors and acknowledgment

LAD is implemented by Christine Solnon. Many thanks to Donald E. Knuth and Yves Deville for enriching discussions.
Show your appreciation to those who have contributed to the project.

## License
For open source projects, say how it is licensed.

## Project status
If you have run out of energy or time for your project, put a note at the top of the README saying that development has slowed down or stopped completely. Someone may choose to fork your project or volunteer to step in as a maintainer or owner, allowing your project to keep going. You can also make an explicit request for maintainers.
