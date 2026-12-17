module
public import Proofs.derivation_span_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.pair_sum_zero_structure
open Matrix Module bounded_height_framework.V.adelic_transcendence_setup

theorem injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, h_deformation, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (h_deformation.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_ring_extension : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_ring_extension)).ne_zero

variable {K : Type} [Field K] [CharZero K]

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K) (x : K) :
    (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def height_splitting_inequality {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) : Fin r → Derivation ℚ K K :=
  fun a => ∑ c, B a c • v c

theorem matrix_derivation_combination_eval {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) (a : Fin r) (x : K) :
    height_splitting_inequality B v a x = ∑ c, B a c * v c x := by
  simp only [height_splitting_inequality, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul]

theorem matrix_derivation_combination_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    height_splitting_inequality A (height_splitting_inequality B v) = height_splitting_inequality (A * B) v := by
  funext a
  simp only [height_splitting_inequality, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrix_derivation_combination_identity {r : ℕ} (v : Fin r → Derivation ℚ K K) : height_splitting_inequality 1 v = v := by
  funext a
  simp [height_splitting_inequality, Matrix.one_apply, ite_smul]

theorem matrix_derivation_span_subset {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (height_splitting_inequality B v)) ≤ Submodule.span K (Set.range v) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem matrix_derivation_invertible_span_eq {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (hAB : A * B = 1) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (height_splitting_inequality B v)) = Submodule.span K (Set.range v) := by
  refine le_antisymm (matrix_derivation_span_subset B v) ?_
  have h := matrix_derivation_span_subset A (height_splitting_inequality B v)
  rwa [matrix_derivation_combination_mul, hAB, matrix_derivation_combination_identity] at h

theorem lie_bracket_scalar_multiplication (f g : K) (u w : Derivation ℚ K K) :
    ⁅f • u, g • w⁆ = (f * g) • ⁅u, w⁆ + (f * u g) • w - (g * w f) • u := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
    Derivation.add_apply, Derivation.sub_apply]
  ring

theorem lie_bracket_span_closed {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (boolean_component_weight : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span K (Set.range v)) {u w : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) (hw : w ∈ Submodule.span K (Set.range v)) :
    ⁅u, w⁆ ∈ Submodule.span K (Set.range v) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  rw [sum_lie]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [lie_bracket_scalar_multiplication]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (boolean_component_weight a b))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.pair_sum_zero_structure

namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
open Matrix Module bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.pair_sum_zero_structure

theorem derivation_span_implies_commuting_basis : lift_preserves_property_derivation_lift_properties := by
  intro expansion 𝒮 X r v boolean_component_weight
  classical
  obtain ⟨⟨hκ, hli⟩, commutator_in_r⟩ := boolean_component_weight
  have h_matrix_identity_2 : derivation_logarithmic_matrix.lattice_pairing_integer_def X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let E : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have h_intro_57 : ∀ y, E y = ∑ a, x a * v a y := fun y => by
      simp only [E, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul]
    have h_forall_b_y : ∀ y ∈ X.κ, E y = 0 := fun y hy => by
      rw [h_intro_57]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hE : E = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis h_matrix_identity_2 E h_forall_b_y]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [h_intro_57, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hE a
  obtain ⟨f, hf⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have h_extra_34 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [h_extra_34, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  let v' := height_splitting_inequality A⁻¹ v
  have dual_basis_eval : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [matrix_derivation_combination_eval]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have h_deg : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, dual_basis_eval, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_deformation : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    matrix_derivation_invertible_span_eq A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ E ∈ Submodule.span X.K (Set.range v'), (∀ b, E (X.T (f b)) = 0) → E = 0 := by
    intro E hE hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hE
    have hβ : β = 0 := funext fun b => (h_deg β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    h_deformation ▸ Submodule.subset_span ⟨a, rfl⟩
  refine ⟨v', ⟨fun a x hx => ?_, ?_⟩, h_deformation, fun a b => house_zero_eq_zero_house_function_and_theta_polynomials _ ?_ fun d => ?_⟩
  · rw [matrix_derivation_combination_eval]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    rw [← h_deg g b, hg, Derivation.zero_apply]
  · rw [h_deformation]
    exact lie_bracket_span_closed v commutator_in_r (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, dual_basis_eval, dual_basis_eval]
    split_ifs <;> simp

theorem diophantine_approximation_invariance : diophantine_invariance := by
  intro 𝒮 X Φ r v v' μ boolean_component_weight h_deformation h_rho_short
  classical
  obtain ⟨e, he, hs⟩ := h_rho_short
  have hg : ∀ a, ∃ c : Fin r → X.K, ∑ b, c b • v' b = v a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (h_deformation ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hg
  have det_bound_divisibility : (Matrix.of g).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    have hsum : ∑ a, c a • v a = 0 := by
      calc ∑ a, c a • v a = ∑ b, (c ᵥ* Matrix.of g) b • v' b := by
            simp only [← hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hc]
    funext a
    exact Fintype.linearIndependent_iff.1 boolean_component_weight.2 c hsum a
  refine ⟨e * (Matrix.of g).map X.ι, ?_, fun a => ?_⟩
  · have is_unit_preserved_under_ring_map : ((Matrix.of g).map X.ι).det = X.ι (Matrix.of g).det := (RingHom.map_det X.ι _).symm
    rw [det_mul, is_unit_preserved_under_ring_map]
    exact mul_ne_zero he ((map_ne_zero X.ι).2 det_bound_divisibility)
  · have h_sum_elim_eq_2 : (fun f => (e * (Matrix.of g).map X.ι) *ᵥ X.log_derivatives v' f) = fun f => e *ᵥ X.log_derivatives v f := by
      funext f
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext a
      simp only [structure_submodule_embedding_data.log_derivatives, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      rw [← hg a, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Finset.sum_div, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul]
    rw [h_sum_elim_eq_2]
    exact hs a

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
