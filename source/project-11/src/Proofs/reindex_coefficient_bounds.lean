import Proofs.house_norm_polynomial_bounds
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open _root_.NumberField MvPolynomial polynomial_norm_bounds

section Field
variable {F : Type} [Field F] [NumberField F]

def index_map_via_inverse_polynomial_system_degree_bounds {d q : ℕ} (num : InfinitePlace F → Fin d) (h_infinite_place : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  h_infinite_place (Function.invFun num ρ)

open Classical in
def extend_coefficients_by_zero_polynomial_system_degree_bounds {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem index_map_roundtrip {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (h_infinite_place : InfinitePlace F → Fin q) (w : InfinitePlace F) : index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place (num w) = h_infinite_place w := by
  unfold index_map_via_inverse_polynomial_system_degree_bounds
  rw [Function.leftInverse_invFun hnum w]

theorem reindex_map_at_indexed_place {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : extend_coefficients_by_zero_polynomial_system_degree_bounds num c (num
        w) i = c w i := by
  unfold extend_coefficients_by_zero_polynomial_system_degree_bounds
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem reindex_map_at_unindexed_place {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : extend_coefficients_by_zero_polynomial_system_degree_bounds num c ρ i = 0 := by
  unfold extend_coefficients_by_zero_polynomial_system_degree_bounds
  rw [if_neg hρ]

theorem reindex_map_bounds {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (norm_inv_two_complex_le_one : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ extend_coefficients_by_zero_polynomial_system_degree_bounds num c ρ i ∧ extend_coefficients_by_zero_polynomial_system_degree_bounds num c ρ i ≤ 1 := by
  unfold extend_coefficients_by_zero_polynomial_system_degree_bounds
  split_ifs
  · exact ⟨norm_inv_two_complex_le_one _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def variable_assignment {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_lift_growth_bound : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (psi_alpha : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : case_sum_type N q d (squared_growth_rate_bound N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_lift_growth_bound ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => psi_alpha g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ, (∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem eval_variable_extraction {N q d r₁ : ℕ} (z : case_sum_type N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (minor_det_poly (𝓞 F) j) = eval_weighted_map (fun b i => z (case_sum_type.y b i)) j := by
  unfold minor_det_poly eval_weighted_map
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
