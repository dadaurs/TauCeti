STATE: DRAFT IN PROGRESS (workflow ahead.js: later units are drafted against the statements of Stmts83.lean while their inputs are being proved). If you are not the draft agent: if this line says DRAFT IN PROGRESS and a file in this folder changed in the last 20 minutes, wait with sleeps until it says DRAFT FINISHED; otherwise write TAKEN OVER here, take over what is in this folder, port it to the committed inputs and finish the unit.
# D3 design (draft agent)
* M_μ := demazureDetPow μ 1 (sup μ) on T_μ (vector bundle for free); κ_{c,Λ} : M_μ(c) ≃ₛₗ[A≅W(A)/p] detLine(filtration of c on W^n/Λ), base-change compatible.
* Sigma functor ⊔_μ T_μ (μ : Fin n → ℕ), M = sigma of M_μ (generic file PointModule/Sigma), α = κ'^-1 ∘ canonical ∘ κ; R2 gives N=wittDetLine, θ.
* wittDetLineMap Λ F := canon(F_c,F) ∘ κ_c ∘ θ_c for ANY c over Λ of a type Fin n → ℕ; c exists: chain of F, type re-indexed to Fin n
  (rank gr_0 ≤ n if A≠0; A=0: constant chain, μ=0). No descent needed for F.
* STATUS: src/D3x/{Sigma,OfKerEq}.lean finished; src/D3x/T4.lean = chain file (κ = chainDetLineEquiv + chainDetLineEquiv_restrict), nearly done (to be polished into Chain.lean).
  Compile: ./c.sh Name [-o] (oleans in lib/). Gotcha: define κ by explicit Nat.rec, not by match (elaboration loops); `restrict` terms: chain with .trans/congrArg, never rw.
* STATUS 2: finished src: Sigma, OfKerEq, Determinant, WittPerfAlg, Chain, Effective, CanonicalEquiv; StubR2 = stub. Next src/D3x/Basic.lean (wittDetLine).
