import Proofs.good_triples_height
import Proofs.siegel_parabolic_covering_3
import Proofs.block_matrix_projections

set_option autoImplicit false
noncomputable section
namespace good_triples_height.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem reindex_preserves_property_growth_bounds_and_lifting {A κ κ' : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (h : F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) (e : κ' ≃ κ) :
    ∃ hl_bound, F.presentation_data_descent_data_frobenius_lifting X (fun p i => θ p (e i)) hl_bound := by
  classical
  refine ⟨𝒯.image (Finset.map e.symm.toEmbedding), fun τ t z => h.ne τ t (funext fun k => by
    simpa using congrFun z (e.symm k)), fun τ t => ?_, fun x x0 ⟨T', t1, t2⟩ hr => ?_⟩
  · obtain ⟨T, a, b⟩ := h.Z_F_family τ t
    exact ⟨_, Finset.mem_image_of_mem _ a, by simpa using b⟩
  · obtain ⟨T, a, rfl⟩ := Finset.mem_image.1 t1
    obtain ⟨τ, t, s, s0, twisted_eval_hom⟩ := h.image (x ∘ e.symm) (fun z => x0 (funext fun i => by simpa using congrFun z (e i)))
      ⟨T, a, by simpa using t2⟩ fun k P p1 p2 => by
        rw [← eval_rename]
        refine hr k _ p1.rename_isHomogeneous fun τ t => ?_
        rw [eval_rename]; convert p2 τ t; ext i; simp
    exact ⟨τ, t, s, s0, funext fun i => by simpa using congrFun twisted_eval_hom (e i)⟩
theorem finsum_single_element {κ : Type} (k : ℕ) : ∀ β : κ →₀ ℕ, β.degree = k → ∃ j : Fin k → κ, β = ∑ l, Finsupp.single (j l) 1 := by
  classical
  induction k with
  | zero => exact fun β h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff β).1 h]; simp⟩
  | succ k ih =>
    intro β h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (fun z => by simp [z] at h : β ≠ 0)
    have e : β = Finsupp.single i 1 + (β - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm
    obtain ⟨j, hj⟩ := ih (β - Finsupp.single i 1) (by rw [e, map_add, Finsupp.degree_single] at h; omega)
    exact ⟨Fin.cons i j, by rw [Fin.sum_univ_succ, e, hj]; simp⟩
open theta_series_lie_algebra in
theorem diagonalization_with_degree_one (transfer_integral_closure : orbit_stabilizer_axioms) {g r M : ℕ} {𝒯 hl_bound} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (product_height : F.presentation_data_descent_data_frobenius_lifting (extended_siegel_domain g r) (co M) hl_bound) :
    ∃ (D : cell_lifting_data g r M ⊥) (e : Fin D.n ≃ coefficient_sum_type g r M), (∀ i, (D.α i).degree = 1) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  let e := (Fintype.equivFin (coefficient_sum_type g r M)).symm
  have s0 : ∀ S ∈ (⊥ : theta_series_lie_algebra.Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  have em : ∀ x : coefficient_sum_type g r M → ℂ, monomial_two_var (fun i => Finsupp.single (e i) 1) x = fun i => x (e i) := fun x => by
    ext i; simp [monomial_two_var]
  obtain ⟨h_main_conditions, m₁⟩ := reindex_preserves_property_growth_bounds_and_lifting product_height e
  refine ⟨⟨_, fun i => Finsupp.single (e i) 1, h_main_conditions, s0, by simpa only [em] using m₁, fun T t T' t' => ?_,
    fun π i => ⟨e.symm (Prod.map id π (e i)), by simp⟩, fun i i' => ⟨by simp, fun S h => by
      simp [(Submodule.mem_bot ℚ).1 h]⟩, fun T t s hs => ?_⟩, e, fun i => by simp, fun T i => congrFun (em _) i⟩
  · rw [em, em, (((transfer_integral_closure g r).2.2 T t).2.2.2.2.2 ⊥ s0).2.2.2]
    constructor
    · rintro ⟨s, s0, h⟩
      obtain ⟨γ, a, b⟩ := graded_alg_hom_iterated.sep T t T' t' ⟨s, s0, funext fun k => by simpa using congrFun h (e.symm k)⟩
      exact ⟨γ, a, T, ⟨0, zero_mem _, by simp [corner_pair]⟩, b⟩
    · rintro ⟨γ, a, _, ⟨S, h, rfl⟩, rfl⟩
      obtain rfl : S = 0 := by simpa [extend_scalars_submodule_theta_series_lie_algebra] using h
      obtain ⟨s, s0, h⟩ := ((graded_alg_hom_iterated.mem γ).1 a).2 T t
      exact ⟨s, s0, funext fun i => by simpa [corner_pair] using congrFun h (e i)⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, h₀⟩
    · exact ⟨0, 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    refine ⟨0, β₀.degree, by simp, fun β h => ?_⟩
    obtain ⟨j, hj⟩ := finsum_single_element _ β (hs β h β₀ h₀).1
    exact ⟨fun l => e.symm (j l), by simpa using hj⟩

def index_type_classifier {g r : ℕ} (i : fin_g_coproduct (g + r)) : ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) ((theta_series_lie_algebra.g_inverse_lipschitz g r).symm i)
open theta_series_lie_algebra in
theorem scaling_power_law {g r : ℕ} (t c : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) (i j : fin_g_coproduct (g + r)) :
    submodule_of_sub c a (v * (t • 1 : neighborhood_structure r ℚ)) ((t • 1 : neighborhood_structure r ℚ)ᵀ * S * (t • 1 : neighborhood_structure r ℚ)) i j = t ^ (index_type_classifier j - index_type_classifier i) * submodule_of_sub c a v S i j := by
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  simp only [submodule_of_sub, pade_approximation_main.fromBlocks_decomp, index_type_classifier, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [sq, mul_assoc]
open theta_series_lie_algebra in
theorem bounded_span_after_conjugation (m1 : seminorm_axioms) (pu : rational_pullback_bounds_axioms) {g r : ℕ} {N ω : ℕ} (triangular_action_conditions : 0 < N) {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, is_block_upper_triangular A)
    (h : ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : matrix_over (g + r) ℤ, B = omega_is_good Z ∧ ∀ i j, |Z i j| ≤ ω}) :
    ∀ A ∈ filter_add_step ((N : ℚ) • 1 : neighborhood_structure r ℚ) 𝔥, A ∈ Submodule.span ℚ {B | B ∈ filter_add_step ((N : ℚ) • 1 : neighborhood_structure r ℚ) 𝔥 ∧
      ∃ Z : matrix_over (g + r) ℤ, B = omega_is_good Z ∧ ∀ i j, |Z i j| ≤ (N ^ 2 * ω : ℕ)} := by
  intro A hA
  obtain ⟨c, a, v, S, x, rfl⟩ := ((pu g r r _).2 𝔥 hp A).1 hA
  let Φ : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over (g + r) ℚ :=
    { toFun := fun B => Matrix.of fun i j => (N : ℚ) ^ (index_type_classifier j - index_type_classifier i) * B i j
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp [mul_left_comm] }
  have e : ∀ c a v S, submodule_of_sub c a (v * ((N : ℚ) • 1 : neighborhood_structure r ℚ)) (((N : ℚ) • 1 : neighborhood_structure r ℚ)ᵀ * S * ((N : ℚ) • 1 : neighborhood_structure r ℚ)) =
    Φ (submodule_of_sub c a v S) := fun c a v S => Matrix.ext (scaling_power_law _ c a v S)
  rw [e]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (h _ x))
  rintro B ⟨b, Z, integer_matrix_one, total_scale⟩
  obtain ⟨c, a, v, S, -, -, y⟩ := (pade_approximation_main.iff_decomposition m1).1 (hp B b)
  refine Submodule.mem_comap.2 <| Submodule.subset_span ⟨((pu g r r _).2 𝔥 hp _).2 ⟨c, a, v, S, y ▸ b, by rw [e, ← y]⟩,
    Matrix.of fun i j => (N : ℤ) ^ (index_type_classifier j - index_type_classifier i) * Z i j, by ext; simp [Φ, integer_matrix_one, omega_is_good], fun i j => ?_⟩
  have : index_type_classifier j ≤ 2 := by unfold index_type_classifier; rcases (g_inverse_lipschitz g r).symm j with _ | _ | _ <;> simp
  rw [of_apply, abs_mul, abs_pow, Nat.abs_cast]
  push_cast
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast triangular_action_conditions) (by omega)) (total_scale i j) (abs_nonneg _) (by positivity)
end good_triples_height.siegel_parabolic_covering
