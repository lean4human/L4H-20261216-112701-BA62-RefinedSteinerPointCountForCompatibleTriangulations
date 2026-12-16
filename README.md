# Refined Steiner point count for compatible triangulations

## Original statement

Two planar point sets in general position with $n$ points each and the same number of hull vertices admit compatible triangulations after adding $k \leq n/10 + 3$ Steiner points to each set.

## Source or original work

The Open Problems Project records the refinement of the Steiner point bound and credits Jeff Danciger, Satyan Devadoss and Don Sheehy.

## Definitions and assumptions

Each original set contains at least three points in general position. The vertex bijection is free on the two augmented point sets. Exterior Steiner points are allowed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Compatible Triangulations

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000038

File SHA-256: 6e40c705ae8840e359738a67f7010b9987e594b737b0a3529c6f3132671034b9

Problem 38, Partial and Related Results, refined numerical Steiner bound

Without a fixed bijection, compatible triangulations can always be
achieved by adding at most a linear number of Steiner
points~\cite{aahk-tct-02}, improved to at most $n/10 + 3$ Steiner points
by Danciger, Devadoss, and Sheehy~\cite{dds-ctpp-06}.
