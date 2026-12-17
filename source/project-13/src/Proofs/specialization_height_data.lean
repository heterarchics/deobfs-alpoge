import Proofs.diophantine_approximation_data

section

noncomputable section
namespace bounded_height_framework.V.height_bound_specialization
open diophantine_approximation_height_bounds NumberField Height Real Module MvPolynomial

def eval_ratio_polynomial (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure auxiliary_decomposition_data_height_bound_specialization (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  finsupp_from_box : ℕ
  pseudo_rank_sum : ℕ
  pair_adjoin_ratios : Fin finsupp_from_box → Fin (P.M + 1)
  s : Fin finsupp_from_box → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin finsupp_from_box → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with pair_adjoin_ratios t = b, eval_ratio_polynomial P b (r t * s t) = den
  c : Fin finsupp_from_box → Fin N → Fin pseudo_rank_sum → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin finsupp_from_box → Fin pseudo_rank_sum → Fin m → Fin P.n → P.K
  expand : ∀ t i, eval_ratio_polynomial P (pair_adjoin_ratios t) (s t) * (f i / P.x (pair_adjoin_ratios t) ^ k) =
    ∑ a, eval_ratio_polynomial P (pair_adjoin_ratios t) (c t i a) * ∏ l, P.pair_matrix_determinant (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    eval_ratio_polynomial P (pair_adjoin_ratios t) (s t * P.g j ^ n) * u t a l i = eval_ratio_polynomial P (pair_adjoin_ratios t) p ∧
    eval_ratio_polynomial P (pair_adjoin_ratios t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = eval_ratio_polynomial P (pair_adjoin_ratios t) p'

def normalized_norm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

structure auxiliary_structure_system_frame {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  e_zero_eq_one_antisymmetric_bilinear_lattice : e 0 = 0
  x_inl_formula : ∀ b, P.x b = ι (γ b) * z (e b)
  surjective_cover : ∀ i, ∃ b, e b = i
  algebraMap_mem_V_iff_mem_O : ∀ b c, ι c ∈ P.pair_adjoin_ratios b
  empty : ∀ j, P.g j = 1
  lift_poly_with_tau_coefficients : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.shift_deriv j (z i.succ.castSucc) = if i = j then 1 else 0

end bounded_height_framework.V.height_bound_specialization
