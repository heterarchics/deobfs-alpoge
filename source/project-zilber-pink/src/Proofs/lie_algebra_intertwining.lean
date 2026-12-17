import Proofs.ad_invariant_decomposition
import Proofs.lie_algebra_intertwining_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Top.U
open Matrix Module almost_complex_lattice_automorphic.L
variable {m : ℕ} {D G H : data_bundle_almost_complex_lattice_automorphic} {y z : vec_2 D.n ℝ} {E : filtration_structure_filtration_weight_decomposition}

theorem bot_iff : D.shift_deriv (D.minimal_sub_object z) = ⊥ ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ z) *ᵥ (ψ ∘ z) = 0 := by
  refine Submodule.span_eq_bot.trans ⟨fun h φ ψ => ?_, fun h => ?_⟩
  · have := toR_mem_span_toR.1 (mem_real_span_sInf.2 fun _ => And.right : z ∈ real_span_lie (D.minimal_sub_object z))
    exact h _ ⟨_, this φ, _, this ψ, rfl⟩
  · have a : ∀ x, (∀ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ x *ᵥ (ψ ∘ z) = 0) →
        ∀ v ∈ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z), ad D.L ℚ x *ᵥ v = 0 := fun x b v c =>
      Submodule.span_le (p := LinearMap.ker (ad D.L ℚ x).mulVecLin).2 (Set.range_subset_iff.2 b) c
    have b := fun x c => a x fun ψ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, a _ (h ψ) x c, neg_zero]
    have c : D.minimal_sub_object z ≤ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z) :=
      sInf_le ⟨fun x u v w => (b x u v w).symm ▸ zero_mem _, toR_mem_span_toR.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩⟩
    rintro _ ⟨x, u, v, w, rfl⟩
    exact b x (c u) v (c w)
theorem epsilon_lift_property {n : ℕ} (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ (0 : vec_2 n ℝ) = 0 := funext fun _ => φ.map_zero
theorem map_complement {κ : Type} {k : κ → ℕ} {β : ∀ i, Matrix (Fin (k i)) (Fin D.n) ℚ} (hy : y ∈ D.X)
    (h : ∀ x, (∀ i, β i *ᵥ x = 0) → ad D.L ℝ y *ᵥ int_to_rat_coe x = 0) {v} (a : ∀ i, map_to_real_x (β i) *ᵥ ad D.L ℝ y *ᵥ v = 0) : ad D.L ℝ y *ᵥ v = 0 := by
  have : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = 0 := ad_real_span_closure (W := ⊥) (U := ⨅ i, LinearMap.ker (β i).mulVecLin)
    (fun x b => h x ((Submodule.mem_iInf _).1 b)) _ (toR_mem_span_toR.2 fun φ => (Submodule.mem_iInf _).2 fun i =>
      (qlinear_map_matrix_vecMul_commute φ _ _).symm.trans (by rw [a, epsilon_lift_property]))
  have b := ad_y_squared_neg_one hy (x := ad D.L ℝ y *ᵥ v) ⟨v, rfl⟩
  rw [this, mulVec_zero] at b
  exact neg_eq_zero.1 b.symm
theorem map_preservation_lie_algebra_intertwining {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {α} (h : intertwines_ad L L' α) : intertwines_ad L L' (map_to_real_x α) := h.bounded_of_le ℝ
theorem composition_of_intertwiners {α z β z'} (a : morphism_data_spectral_diophantine_framework D G α z) (b : morphism_data_spectral_diophantine_framework G H β z') : morphism_data_spectral_diophantine_framework D H (β * α) (map_to_real_x β *ᵥ z + z') := by
  refine ⟨intertwines_ad.mul a.lie b.lie, ⟨?_, bot_iff.2 fun φ ψ => ?_⟩, fun y h => ?_, fun x e y h =>
    map_complement (κ := Unit) (β := fun _ => α) h (fun x c => a.ker x (c ()) y h) fun _ => ?_⟩
  · rw [rat_det_mul, ← Matrix.mul_assoc, ad_additive_adjoint_structure_constants, Matrix.add_mul, b.exists_commute.1, add_zero, ← map_preservation_lie_algebra_intertwining b.lie, Matrix.mul_assoc, a.exists_commute.1,
      Matrix.mul_zero]
  · have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad H.L ℚ (ψ ∘ z') *ᵥ β *ᵥ x = 0 := fun ψ x => by
      rw [← ad_map_linear_eq, ← coe_matrix_vecMul_commute, mulVec_mulVec, b.exists_commute.1, zero_mulVec, epsilon_lift_property]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (map_to_real_x β *ᵥ z + z') = β *ᵥ (ψ ∘ z) + ψ ∘ z' := fun ψ => by
      rw [← qlinear_map_matrix_vecMul_commute]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, c, ← intertwines_ad.commutator_x b.lie, bot_iff.1 a.exists_commute.2, bot_iff.1 b.exists_commute.2, ad_antisymmetric_simultaneous_diagonalization_lie, c]
    simp
  · rw [rat_det_mul, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]
    exact b.mem _ (a.mem y h)
  · have := b.ker (α *ᵥ x) (by rwa [mulVec_mulVec]) _ (a.mem y h)
    rwa [← coe_matrix_vecMul_commute, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_mulVec (int_to_rat_coe x) (ad G.L ℝ z), a.exists_commute.1, zero_mulVec, add_zero, ← (map_preservation_lie_algebra_intertwining a.lie).commutator_x] at this
theorem intertwiner_trivial_at_zero (hc : Lie.main_structural_properties) {α J} (h : intertwines_ad D.L G.L α) (i : Function.Injective α.mulVec) (a : J ∈ D.X) (b : map_to_real_x α *ᵥ J ∈ special_mu_set G.L)
    (c : G.y₀ ∈ affine_set G.L (map_to_real_x α *ᵥ J)) : morphism_data_spectral_diophantine_framework D G α 0 := by
  refine ⟨h, ⟨by rw [ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mul], bot_iff.2 fun φ ψ => by rw [epsilon_lift_property ψ, mulVec_zero]⟩, fun y u => ?_, fun x e y _ => ?_⟩
  · rw [add_zero]
    exact (connectedComponentIn_eq c).le ((map_preservation_lie_algebra_intertwining h).good_dim hc b ((connectedComponentIn_eq a).le u))
  · rw [i (e.trans (mulVec_zero α).symm), show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
theorem range_is_submodule_lie_algebra_intertwining {α} (h : intertwines_ad G.L D.L α) : D.Sub (LinearMap.range α.mulVecLin) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.commutator_x x y⟩

namespace transfer_structure_transfer_structure_and_integral_closure
variable {F : Fin m → data_bundle_almost_complex_lattice_automorphic} {ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ} {π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ} (d : transfer_structure_transfer_structure_and_integral_closure D F ι π)
include d
theorem signed_sup_helper : ∑ j, map_to_real_x (ι j) * map_to_real_x (π j) = 1 := by
  simp only [← rat_det_mul]
  exact (matrix_rat_cast_sum _).symm.trans (by rw [d.sum, matrix_map_rat_cast_one])
theorem probability_x (u : ∀ j, vec_2 (F j).n ℝ) (i) : map_to_real_x (π i) *ᵥ ∑ j, map_to_real_x (ι j) *ᵥ u j = u i :=
  pi_mulVec_sum_eq (fun j => ((d.submatrix_2 j).bounded_of_le ℝ).one) (fun i j e => by rw [← matrix_map_rat_cast_mul, d.weight_equiv_negation i j e, matrix_rat_cast_zero]) u i
theorem lift_zero_mem : y ∈ D.X ↔ ∀ j, map_to_real_x (π j) *ᵥ y ∈ (F j).X := ⟨fun h j => ((d.submatrix_2 j).hom (d.y0_in_domain_X j)).2 y h, fun h =>
  ((isPreconnected_univ_pi (s := fun j => (F j).X) fun _ => isPreconnected_connectedComponentIn).image
    (fun u => ∑ j, map_to_real_x (ι j) *ᵥ u j) (continuous_finsetSum _ fun j _ =>
      continuous_const.matrix_mulVec (continuous_apply j)).continuousOn).subset_connectedComponentIn
    ⟨_, fun j _ => (d.y0_in_domain_X j).symm ▸ mem_connectedComponentIn (F j).mem, gaussian_sum_multidim_bound d.signed_sup_helper D.y₀⟩ (by
      rintro _ ⟨u, a, rfl⟩
      exact kernel_decomposition_via_partition (fun j => (d.submatrix_2 j).bounded_of_le ℝ) d.signed_sup_helper fun j =>
        (congrArg (· ∈ special_mu_set (F j).L) (d.probability_x u j)).mpr (connectedComponentIn_subset _ _ (a j trivial)))
    ⟨_, fun j _ => h j, gaussian_sum_multidim_bound d.signed_sup_helper y⟩⟩
theorem lift_concat {B : Fin m → data_bundle_almost_complex_lattice_automorphic} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} {α : ∀ j, Matrix (Fin (F j).n) (Fin (B j).n) ℚ}
    {z : ∀ j, vec_2 (F j).n ℝ} (h : ∀ j, G.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ int_to_rat_coe x = 0)
    (a : ∀ j, morphism_data_spectral_diophantine_framework (B j) (F j) (α j) (z j)) : ∃ γ, (∀ j, π j * γ = α j * ρ j) ∧ morphism_data_spectral_diophantine_framework G D γ (∑ j, map_to_real_x (ι j) *ᵥ z j) := by
  have g : ∀ i, π i * ∑ j, ι j * (α j * ρ j) = α i * ρ i := fun i => ext_of_mulVec_single fun l => by
    rw [← mulVec_mulVec, sum_mulVec]
    simp only [← mulVec_mulVec _ (ι _)]
    exact pi_mulVec_sum_eq (fun j => (d.submatrix_2 j).one) d.weight_equiv_negation _ i
  refine ⟨_, g, ?_⟩
  have e := d.probability_x z
  generalize ∑ j, map_to_real_x (ι j) *ᵥ z j = ζ at e
  generalize ∑ j, ι j * (α j * ρ j) = γ at g
  refine ⟨fun x => partition_of_unity_matrix_separation d.sum fun j => ?_, ⟨partition_of_unity_matrix_separation d.signed_sup_helper fun j => ?_, bot_iff.2 fun φ ψ => partition_of_unity_separation d.sum fun j => ?_⟩,
    fun y u => d.lift_zero_mem.2 fun j => ?_, fun x u y v => map_complement v (fun x c => k x c y v) fun j => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.submatrix_2 j).existence_of_commuting_projection, mulVec_mulVec, Matrix.mul_assoc _ (π j), g]
    exact intertwines_ad.mul (h j).1 (a j).lie x
  · rw [← Matrix.mul_assoc, map_preservation_lie_algebra_intertwining (d.submatrix_2 j).existence_of_commuting_projection, e, Matrix.mul_assoc, ← rat_det_mul, g, rat_det_mul, ← Matrix.mul_assoc, (a j).exists_commute.1,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [(d.submatrix_2 j).existence_of_commuting_projection.commutator_x, ← qlinear_map_matrix_vecMul_commute, ← qlinear_map_matrix_vecMul_commute, e, bot_iff.1 (a j).exists_commute.2, mulVec_zero]
  · rw [mulVec_add, e, mulVec_mulVec, ← rat_det_mul, g, rat_det_mul, ← mulVec_mulVec]
    exact (a j).mem _ ((h j).2 y u)
  · rw [(map_preservation_lie_algebra_intertwining (h j).1).commutator_x, coe_matrix_vecMul_commute]
    exact (a j).ker _ (by rw [mulVec_mulVec, ← g, ← mulVec_mulVec, u, mulVec_zero]) _ ((h j).2 y v)
theorem four_point_cayley_matrix {U₀} {V : ∀ j, nat_le_mul_class (F j).n} (s : D.Sub U₀) (f : ∀ j, complex_structure_matrix (F j) (V j)) (h : ∀ j, ∀ x ∈ V j, ∃ u ∈ U₀, π j *ᵥ u = x) :
    complex_structure_matrix D U₀ := ⟨s, fun x _ => by
  rw [← gaussian_sum_multidim_bound d.sum x]
  refine sum_mem fun j _ => (Submodule.mem_comap (f := (ι j).mulVecLin) (x := π j *ᵥ x)).1
    (Submodule.span_le.2 ?_ ((f j).2 trivial))
  rintro _ ⟨ω, a, v, b, rfl⟩
  obtain ⟨u, c, rfl⟩ := h j v b
  refine Submodule.subset_span ⟨ι j * ω * π j, fun z => ?_, u, c, by simp [Matrix.mul_assoc]⟩
  rw [Matrix.mul_assoc, (d.submatrix_2 j).existence_of_commuting_projection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.submatrix_2 j).inverse_map_roundtrip,
    Matrix.mul_assoc (ι j), a, ← Matrix.mul_assoc (ι j)]⟩
theorem pre (cm : Lie.matrix_entrywise_bounded_analytic E) (h : ∀ j, ∃ p : main_hypothesis_bundle_derivation_property_equivalence (F j) E, p.holds_free_lattice_evaluation) : ∃ p : main_hypothesis_bundle_derivation_property_equivalence D E, p.holds_free_lattice_evaluation := by
  choose p hp using h
  choose Q q_bracket_bound pm_identity using fun a : Σ j, Fin (p j).m => pair_preserved_under_map (J' := D.y₀) ((p a.1).P a.2) (d.submatrix_2 a.1).log_house
    (by rw [← d.y0_in_domain_X]; exact (((d.submatrix_2 a.1).bounded_of_le ℝ).inverse_map_roundtrip _).symm)
    (fun i e => (((p a.1).P a.2).mem i).1 (by rw [← ((d.submatrix_2 a.1).bounded_of_le ℂ).iInf_mem_x (((p a.1).P a.2).e i), e, mulVec_zero])) rfl
  let s := (finSigmaFinEquiv (n := fun j => (p j).m)).symm
  have c : ∀ a b : Σ j, Fin (p j).m, a ≠ b →
      ((p a.1).U a.2).map (ι a.1).mulVecLin ≤ D.exists_commute (((p b.1).U b.2).map (ι b.1).mulVecLin) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e _ ⟨u, hu, rfl⟩
    refine mem_iff_ad_zero.2 ?_
    rintro _ ⟨v, boolean_component_weight, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, (d.submatrix_2 j).inc, ← mulVec_mulVec, ← mulVec_mulVec]
    by_cases t : i = j
    · subst t
      rw [(d.submatrix_2 i).iInf_mem_x, mem_iff_ad_zero.1 ((p i).sum.2 a b (fun t => e (t ▸ rfl)) hu) v boolean_component_weight, mulVec_zero]
    · rw [mulVec_mulVec u, d.weight_equiv_negation j i t, zero_mulVec, mulVec_zero, mulVec_zero]
  refine ⟨⟨_, _, _, _, fun k => Q (s k), cm, ⟨?_, fun i j e => c _ _ (s.injective.ne e)⟩, fun k => ?_⟩, fun k => ?_⟩
  · rw [s.iSup_comp (g := fun a => ((p a.1).U a.2).map (ι a.1).mulVecLin), iSup_sigma, eq_top_iff]
    intro x _
    rw [← gaussian_sum_multidim_bound d.sum x]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact (Submodule.map_iSup (ι j).mulVecLin (p j).U).le ⟨_, (p j).sum.1.ge trivial, rfl⟩
  · rw [q_bracket_bound]
    exact ((p _).opaque_composition_claim _).imp_left (pm_identity _)
  · simp only [q_bracket_bound]
    exact hp _ _
end transfer_structure_transfer_structure_and_integral_closure

theorem prod_card_bound : direct_sum_construction := fun m F => by
  obtain ⟨D, ι, π, d⟩ := exists_partition_of_unity_for_function F
  have p := pi_mulVec_sum_eq (fun j => (d.submatrix_2 j).one) d.weight_equiv_negation
  refine ⟨D, ι, fun j x => ⟨(d.submatrix_2 j).log_house x, fun i e => ?_⟩, ⟨fun x y e => funext fun i => ?_, fun x => ⟨_, gaussian_sum_multidim_bound d.sum x⟩⟩,
    fun y => d.lift_zero_mem.trans (by simp only [d.probability_x]), fun E => d.pre⟩
  · rw [(d.submatrix_2 j).inc, Matrix.mul_assoc, d.weight_equiv_negation j i e, Matrix.mul_zero]
  · exact (p x i).symm.trans ((congrArg _ e).trans (p y i))
theorem le_R_implies_le_E {B : Fin m → data_bundle_almost_complex_lattice_automorphic} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} (cm : Lie.matrix_entrywise_bounded_analytic E) (h : ∀ j, G.Hom (B j) (ρ j))
    (s : ∀ j, Function.Surjective (ρ j).mulVec) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ int_to_rat_coe x = 0)
    (a : ∀ j, ∃ F α, morphism_data_spectral_diophantine_framework (B j) F α 0 ∧ complex_structure_matrix F (LinearMap.range α.mulVecLin) ∧ ∃ p : main_hypothesis_bundle_derivation_property_equivalence F E, p.holds_free_lattice_evaluation) :
    ∃ D α, morphism_data_spectral_diophantine_framework G D α 0 ∧ complex_structure_matrix D (LinearMap.range α.mulVecLin) ∧ ∃ p : main_hypothesis_bundle_derivation_property_equivalence D E, p.holds_free_lattice_evaluation := by
  choose F α a b c using a
  obtain ⟨D, ι, π, d⟩ := exists_partition_of_unity_for_function F
  obtain ⟨γ, g, l⟩ := d.lift_concat h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at l
  refine ⟨D, γ, l, d.four_point_cayley_matrix (range_is_submodule_lie_algebra_intertwining l.lie) b ?_, d.pre cm c⟩
  rintro j _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := s j x
  exact ⟨_, ⟨u, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g, mulVec_mulVec]⟩
end almost_complex_lattice_automorphic.Top.U
