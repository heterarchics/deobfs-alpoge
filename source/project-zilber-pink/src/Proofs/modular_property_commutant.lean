import Proofs.automorphic_transfer_framework_2
import Proofs.gl_n_integer_embedding
import Proofs.bounded_prime_finiteness

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open almost_complex_lattice_automorphic.bounded_lattice_approximation (integral_form_monotone)
open automorphic_transfer_framework (lie_bracket_decomposition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n l : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {G : Type} [Group G] {ρ : Bool → G →* D.tag_of 3} {𝒯 : Set (Bool → vec_2 D.n ℝ)} {Λ : Set (sq_matrix D.n ℤ)}
  {U V W : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {v w : sq_matrix D.n ℤ}

theorem bilinear_deriv_lift {E : Type} [AddCommGroup E] [Module ℚ E] (B : vec_2 n ℚ →ₗ[ℚ] vec_2 n ℚ →ₗ[ℚ] E) (a M : sq_matrix n ℚ) :
    ∑ i, ∑ j, (a * M * aᵀ) i j • B (Pi.single i 1) (Pi.single j 1) = ∑ k, ∑ l, M k l • B (a *ᵥ Pi.single k 1) (a *ᵥ Pi.single l 1) := by
  have e : ∀ k, a *ᵥ Pi.single k 1 = ∑ i, a i k • (Pi.single i 1 : vec_2 n ℚ) := fun k => by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have s : ∀ f : Fin n → Fin n → Fin n → Fin n → E, ∑ i, ∑ j, ∑ l, ∑ k, f i j l k = ∑ k, ∑ l, ∑ j, ∑ i, f i j l k := fun f =>
    calc _ = ∑ p : (Fin n × Fin n) × Fin n × Fin n, f p.1.1 p.1.2 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by simp only [Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [s]
  simp only [mul_comm, mul_left_comm]
theorem relation_conjugation_invariance_bounded_order_commutator_properties (α : D.tag_of 3) (h : lie_bracket_decomposition D y v w) : lie_bracket_decomposition D (multiplicative_action_instance α.1 y) (α.1.1 * v * α.1⁻¹.1) (α.1.1 * w * α.1⁻¹.1) := by
  obtain ⟨V, N, p, q, t, pr, e⟩ := h
  have property_N := rho_structure.gamma_in_level3_implies_L_property α
  refine ⟨_, N, _, q, (rho_structure.action_preserves_subspace_and_rank α t.1).2.2 t, predicate_preserved_under_conjugation property_N pr, ?_⟩
  have m : ∀ u : sq_matrix D.n ℤ, (α.1.1 * u * α.1⁻¹.1).map (Int.cast : ℤ → ℚ) = gl_int_to_matrix_R ℚ α.1 * u.map Int.cast * gl_int_to_matrix_R ℚ α.1⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℚ)))
  have i := (gl_int_to_matrix_R_inv (R := ℚ) α.1).2
  have u := (M_nonsingular (R := ℚ) D.mem).isUnit
  have k : gl_int_to_matrix_R ℚ α.1⁻¹ * (transpose_relation D.L ℚ)⁻¹ = (transpose_relation D.L ℚ)⁻¹ * (gl_int_to_matrix_R ℚ α.1)ᵀ := by
    linear_combination (norm := noncomm_ring) -(transpose_relation D.L ℚ)⁻¹ * M_invariant_under_int_symplectic (R := ℚ) property_N * gl_int_to_matrix_R ℚ α.1⁻¹ * (transpose_relation D.L ℚ)⁻¹ -
      nonsing_inv_mul _ u * gl_int_to_matrix_R ℚ α.1⁻¹ * (transpose_relation D.L ℚ)⁻¹ + (transpose_relation D.L ℚ)⁻¹ * (gl_int_to_matrix_R ℚ α.1)ᵀ * transpose_relation D.L ℚ * (gl_int_to_matrix_R_inv (R := ℚ) α.1).1 * (transpose_relation D.L ℚ)⁻¹ +
      (transpose_relation D.L ℚ)⁻¹ * (gl_int_to_matrix_R ℚ α.1)ᵀ * mul_nonsing_inv _ u
  rw [m, m, m, e, mul_assoc _ (gl_int_to_matrix_R ℚ α.1⁻¹), k, ← mul_assoc, mul_assoc _ (p.map _), mul_smul_comm, smul_mul_assoc]
  generalize v.map (Int.cast : ℤ → ℚ) = z
  refine congrArg _ (Eq.trans ?_ (bilinear_deriv_lift (LinearMap.mk₂ ℚ (fun a b => ⁅ad_linear_map_simultaneous_diagonalization_lie D.L ℚ a, ⁅ad_linear_map_simultaneous_diagonalization_lie D.L ℚ b, gl_int_to_matrix_R ℚ α.1 * z * gl_int_to_matrix_R ℚ α.1⁻¹⁆⁆)
    (by simp) (by simp) (by simp) (by simp)) _ _).symm)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  change _ = ⁅ad D.L ℚ _, ⁅ad D.L ℚ _, _⁆⁆
  have j : ∀ A, gl_int_to_matrix_R ℚ α.1⁻¹ * (gl_int_to_matrix_R ℚ α.1 * A) = A := fun A => by rw [← mul_assoc, i, one_mul]
  simp only [ad_conjugation_by_int property_N, Ring.lie_def, mul_sub, sub_mul, mul_assoc, j]

def approx_vec (C : Set (sq_matrix n ℤ)) (l : ℕ) (P : sq_matrix n ℤ → Prop) : Prop :=
  (∀ w, P w) ∨ ∃ K : Submodule (ZMod l) (sq_matrix n (ZMod l)), (∃ w ∈ C, gamma_existence_2 l w ∉ K) ∧ ∀ w, gamma_existence_2 l w ∉ K → P w
theorem exists_close_index {ι : Type} [Fintype ι] {C : Set (sq_matrix n ℤ)} {P : ι → sq_matrix n ℤ → Prop} (hl : l.Prime) (c : Fintype.card ι < l)
    (h : ∀ i, approx_vec C l (P i)) : ∃ w ∈ Submodule.span ℤ C, ∀ i, P i w := by
  classical
  have := Fact.mk hl
  choose K a b using fun i : {i // ¬ ∀ w, P i w} => (h i).resolve_left i.2
  obtain ⟨u, -, m⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ
    (fun i => (K i).comap (Submodule.span (ZMod l) (gamma_existence_2 l '' C)).subtype) (fun i e => (a i).elim fun w k =>
      k.2 (Submodule.eq_top_iff'.1 e ⟨_, Submodule.subset_span ⟨w, k.1, rfl⟩⟩)) (by
        rw [ENat.card_eq_coe_fintype_card, ZMod.card]
        exact_mod_cast (Fintype.card_subtype_le _).trans_lt c))
  obtain ⟨w, k, e⟩ : ∃ w ∈ Submodule.span ℤ C, gamma_existence_2 l w = u.1 := Submodule.span_induction
    (p := fun u _ => ∃ w ∈ Submodule.span ℤ C, gamma_existence_2 l w = u) (by rintro _ ⟨w, k, e⟩; exact ⟨w, Submodule.subset_span k, e⟩)
    ⟨0, zero_mem _, by ext; simp⟩ (fun _ _ _ _ ⟨w, k, e⟩ ⟨w', k', e'⟩ => ⟨_, add_mem k k', by rw [← e, ← e']; ext; simp⟩)
    (fun s _ _ ⟨w, k, e⟩ => ⟨_, Submodule.smul_mem _ (s.cast : ℤ) k, by
      rw [← e]; ext; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ZMod.intCast_cast, ZMod.cast_id', id]⟩) u.2
  exact ⟨w, k, fun i => by_contra fun q => q (b ⟨i, fun z => q (z w)⟩ w fun z => m
    (Set.mem_biUnion (Finset.mem_univ (⟨i, fun z => q (z w)⟩ : {i // ¬ ∀ w, P i w})) (show u.1 ∈ _ from e ▸ z)))⟩
theorem modular_property_implication {C : Set (sq_matrix n ℤ)} {P : sq_matrix n ℤ → Prop} {q : Prop} (h : q → approx_vec C l P) : approx_vec C l fun w => q → P w := by
  by_cases k : q
  exacts [Or.imp (fun a w _ => a w) (fun ⟨K, a, b⟩ => ⟨K, a, fun w m _ => b w m⟩) (h k), .inl fun _ a => absurd a k]
theorem modular_property_conjugation_transfer (α : D.tag_of 3) {P P' : sq_matrix D.n ℤ → Prop} (k : ∀ w, P (α.1.1 * w * α.1⁻¹.1) → P' w)
    (h : approx_vec {w | lie_bracket_decomposition D (multiplicative_action_instance α.1 y) (α.1.1 * v * α.1⁻¹.1) w} l P) : approx_vec {w | lie_bracket_decomposition D y v w} l P' := by
  refine h.imp (fun a w => k w (a _)) fun ⟨K, ⟨w, a, b⟩, c⟩ => ⟨K.comap (LinearMap.mulRight _ (gamma_existence_2 l α.1⁻¹.1) ∘ₗ
    LinearMap.mulLeft _ (gamma_existence_2 l α.1.1)), ⟨α.1⁻¹.1 * w * α.1.1, ?_, fun m => b ?_⟩, fun w m => k w (c _ (by rwa [rho_structure.reduction_mul_multiplicative, rho_structure.reduction_mul_multiplicative]))⟩
  · have := relation_conjugation_invariance_bounded_order_commutator_properties α⁻¹ a
    rw [Subgroup.coe_inv, rho_structure.action_inv_right, inv_inv] at this
    simpa only [Set.mem_ofPred_eq, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using this
  · have : gamma_existence_2 l α.1.1 * gamma_existence_2 l (α.1⁻¹.1 * w * α.1.1) * gamma_existence_2 l α.1⁻¹.1 ∈ K := m
    simpa only [← rho_structure.reduction_mul_multiplicative, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this

def transfer_data_structure_weight_decomposition_proximity (Λ : Set (sq_matrix D.n ℤ)) (a : vec_2 D.n ℝ) : Prop := ∀ z : sq_matrix D.n ℝ, (∀ u ∈ span_of_integer_set Λ, Commute u z) → diophantine_approx_class a a z = 0
theorem mt_implies {z : sq_matrix D.n ℝ} (h : ∀ u ∈ Λ, Commute (int_to_real_matrix u) z) : ∀ u ∈ span_of_integer_set Λ, Commute u z := fun u m =>
  sub_eq_zero.1 (cast_image_submodule_extension (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (fun u k => sub_eq_zero.2 (h u k)) u m)
theorem commutant_orthogonal_subspace_exists (Λ : Set (sq_matrix D.n ℤ)) : ∃ W : nat_le_mul_class D.n, ∀ a, a ∈ real_span_lie W ↔ transfer_data_structure_weight_decomposition_proximity Λ a := by
  have f : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (A : sq_matrix D.n ℝ) (z : sq_matrix D.n ℚ), (A * map_to_real_x z).map φ = A.map φ * z ∧ (map_to_real_x z * A).map φ = z * A.map φ :=
    fun φ A z => by
      constructor <;> ext <;> simp only [map_to_real_x, mul_apply, map_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
      · rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have t : ∀ u : sq_matrix D.n ℤ, int_to_real_matrix u = map_to_real_x (u.map Int.cast) := fun u => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨⨅ (z : sq_matrix D.n ℚ) (_ : ∀ u ∈ Λ, Commute (u.map Int.cast) z),
    LinearMap.eqLocus (LinearMap.mulRight ℚ z ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ) (LinearMap.mulLeft ℚ z ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ), fun a => ⟨fun m z c => ?_, fun h => ?_⟩⟩
  · refine sub_eq_zero.2 ((real_span_le_iff (W := LinearMap.eqLocus (LinearMap.mulRight ℝ z ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) (LinearMap.mulLeft ℝ z ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ))).2
      (fun b k => ?_) m)
    change ad D.L ℝ _ * z = z * ad D.L ℝ _
    rw [ad_real_commutes_with_coe]
    refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k (z.map φ)) fun u q =>
      (f φ z _).2.symm.trans ((congrArg (·.map φ) (t u ▸ (c _ (cast_mem_image q)).eq)).trans (f φ z _).1)
    rw [map_sub, sub_eq_zero]
    exact congrFun₂ ((f φ z _).2.trans (Eq.trans this (f φ z _).1.symm)) i j
  · refine toR_mem_span_toR.2 fun φ => (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun c => ?_
    have e : (ad D.L ℝ a).map φ = ad D.L ℚ (φ ∘ a) := by
      ext; simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h (map_to_real_x z) (mt_implies fun u q => by
      rw [t]; exact (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x (c u q).eq).trans (rat_det_mul _ _)))))
    exact show ad D.L ℚ (φ ∘ a) * z = z * ad D.L ℚ (φ ∘ a) from e ▸ (f φ _ z).1.symm.trans (Eq.trans this (f φ _ z).2)
theorem transfer_data_structure_weight_decomposition_proximity.ad (st : Stab (diophantine_approx_class y y) Λ) (h : transfer_data_structure_weight_decomposition_proximity Λ x) : transfer_data_structure_weight_decomposition_proximity Λ (ad D.L ℝ y *ᵥ x) := fun z c => by
  have a := h z c
  have b := h (diophantine_approx_class y y z) fun u m => by
    have p := (c u m).eq
    have q := (c _ (st u m)).eq
    rw [bracket_expand] at q ⊢
    change _ * _ = _ * _
    linear_combination (norm := noncomm_ring) almost_complex_lattice_automorphic.ad D.L ℝ y * p - p * almost_complex_lattice_automorphic.ad D.L ℝ y - q
  simp only [bracket_expand, ad_antisymmetry_lie_algebra_adjoint_properties] at a b ⊢
  linear_combination (norm := noncomm_ring) almost_complex_lattice_automorphic.ad D.L ℝ y * a - a * almost_complex_lattice_automorphic.ad D.L ℝ y - b
def main_hypothesis_bundle_derivations_valuations_frobenius (𝒯 : Set (Bool → vec_2 D.n ℝ)) (v : sq_matrix D.n ℤ) (y : vec_2 D.n ℝ) : Prop := ∃ V W, D.stewart_theorem_identity V y ∧ V ≠ ⊥ ∧ V ≤ W ∧ real_span_lie W ⊓ D.pp y ≤ real_span_lie V ∧
  (∀ t ∈ 𝒯, D.compatible_tau_lie W (t false)) ∧ ∀ a ∈ real_span_lie V, diophantine_approx_class a a (int_to_real_matrix v) = 0
theorem construct_H_from_e (lv : F.theta_abelian_variety_heights) (F : compatible_family_truncated_gauge_approximation ρ 𝒯) {s} (hs : s ∈ 𝒯) (i : structure_involution_properties (ρ false) (ρ false) Λ) (st : Stab (diophantine_approx_class (s false) (s false)) Λ)
    (t : D.stewart_theorem_identity V (s false)) (e : ∀ a ∈ D.pp (s false), a ∈ real_span_lie V ↔ transfer_data_structure_weight_decomposition_proximity Λ a) (b : transfer_data_structure_weight_decomposition_proximity Λ x) (ne : ad D.L ℝ (s false) *ᵥ x ≠ 0)
    (z : ∀ a ∈ real_span_lie V, diophantine_approx_class a a (int_to_real_matrix v) = 0) : main_hypothesis_bundle_derivations_valuations_frobenius 𝒯 v (s false) := by
  obtain ⟨W, m⟩ := commutant_orthogonal_subspace_exists Λ
  have block_extract_lower_right : D.Sub W := fun a p a' p' => coe_mem_real_span_iff.1 ((m _).2 fun z c => by
    have u := (m _).1 (coe_mem_real_span p) z c
    have u' := (m _).1 (coe_mem_real_span p') z c
    rw [← ad_real_mulVec_coe]
    simp only [bracket_expand, ad_antisymmetry_lie_algebra_adjoint_properties] at u u' ⊢
    linear_combination (norm := noncomm_ring) ad D.L ℝ (int_to_rat_coe a) * u' + u * ad D.L ℝ (int_to_rat_coe a') - ad D.L ℝ (int_to_rat_coe a') * u - u' * ad D.L ℝ (int_to_rat_coe a))
  have k := @ad_diff_preserves_span _ _ _ _ _ lv F W fun γ a p => coe_mem_real_span_iff.1 (by
    rw [bounded_lattice_approximation.rat_coe_mulVec_commute, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]
    refine (m _).2 fun z c => ?_
    have g := inverse_right_mul_eq_one (ρ false γ)
    have g' := proj_first_component (ρ false γ)
    have := (m _).1 (coe_mem_real_span p) (int_to_real_matrix (ρ false γ)⁻¹.1.1 * z * int_to_real_matrix (ρ false γ).1.1) fun u q => by
      have := (c _ (conjugation_preserves_span (i γ) u q)).eq
      change _ * _ = _ * _
      generalize int_to_real_matrix (ρ false γ).1.1 = A, int_to_real_matrix (ρ false γ)⁻¹.1.1 = B at *
      linear_combination (norm := noncomm_ring) B * this * A - g' * u * B * z * A + B * z * A * u * g'
    rw [bracket_expand] at this ⊢
    rw [adjoint_conjugation_formula lv]
    generalize int_to_real_matrix (ρ false γ).1.1 = A, int_to_real_matrix (ρ false γ)⁻¹.1.1 = B, ad D.L ℝ (int_to_rat_coe a) = X at *
    linear_combination (norm := noncomm_ring) A * this * B - A * X * B * z * g + g * z * A * X * B)
  refine ⟨V, W, t, fun h0 => ne ?_, t.2 W block_extract_lower_right fun a p => (m a).2 ((e a p.2).1 p.1), fun a p => (e a p.2).2 ((m a).1 p.1),
    fun τ hτ => ⟨(F.mem τ hτ).1 _, block_extract_lower_right, fun a p => ?_⟩, z⟩
  · refine (real_span_le_iff (U := V) (W := ⊥)).2 (fun w k => ?_) ((e _ ⟨_, rfl⟩).2 (b.ad st))
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · rw [← sub_add_cancel (τ false) (s false), ad_additive_adjoint_structure_constants, add_mulVec]
    exact add_mem (k hτ hs (coe_mem_real_span p)) ((m _).2 (((m _).1 (coe_mem_real_span p)).ad st))

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
