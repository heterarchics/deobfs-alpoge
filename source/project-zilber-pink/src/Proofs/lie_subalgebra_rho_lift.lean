import Proofs.condition_implication_chain
import Proofs.tale_specialization_bound
import Proofs.representation_matrix_map
import Proofs.modular_matrix_reduction
import Proofs.antisymmetric_lie_algebra
import Proofs.ring_hom_polynomial_eval

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties
open matrix_quadratic_form_bounds (matrix_over toR omega_is_good cast_to_complex)
open E (vector_field_and_frame_conditions)
open p_adic_galois_framework (fixed_weight_structure)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : matrix_quadratic_form_bounds.triplet_structure g} {i : matrix_over g ℚ}

lemma rho_map_compatibility {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (x : vec_2 D.n K) : (block_embed ρ K x).map φ = ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp only [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    mul_comm (x _), ← Rat.smul_def, Function.comp_apply, mul_comm (φ _)]
lemma rho_inj_on_preserved (h : Set.InjOn ρ U) : Set.InjOn (block_embed ρ ℂ) (cons_bit U) := fun x a z b e => sub_eq_zero.1 (funext fun j =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h (lie_algebra_galois_descent.1 (sub_mem a b) φ) U.zero_mem (by
    rw [← rho_map_compatibility, map_sub, e, sub_self, map_zero, Matrix.map_zero _ (map_zero φ)])) j)
lemma map_preserves_lie_subspace {W : matrix_quadratic_form_bounds.Lie g} {Y : matrix_over g ℝ} (h : Y ∈ matrix_quadratic_form_bounds.real_span_lie W) (φ : ℝ →ₗ[ℚ] ℚ) : Y.map φ ∈ W := by
  induction h using Submodule.span_induction generalizing φ with
  | mem Y h =>
    obtain ⟨A, a, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => ((mul_comm _ _).trans ((φ.map_smul (A i j) 1).symm.trans
      (congrArg φ (Rat.smul_one_eq_cast ℝ _)))).symm) (W.smul_mem (φ 1) a)
  | zero => exact (Matrix.map_zero _ (map_zero φ)).symm ▸ W.zero_mem
  | add Y Z _ _ a b => exact (Matrix.map_add _ (map_add φ) Y Z).symm ▸ W.add_mem (a φ) (b φ)
  | smul c Y _ a => exact a (φ ∘ₗ LinearMap.mulLeft ℚ c)
lemma commute_map_rational_counting_bounds_and_lie_subalgebra_lifts {Y : matrix_over g ℝ} {w : matrix_over g ℚ} (h : Commute (toR w) Y) (φ : ℝ →ₗ[ℚ] ℚ) : w * Y.map φ = Y.map φ * w := Matrix.ext fun a b => by
  have := congrArg φ (congrFun (congrFun h.eq a) b)
  simp only [mul_apply, toR, map_apply, mul_comm (Y _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (φ _)] using this
lemma toR_preserves_matrix_mul (a b : matrix_over g ℚ) : toR (a * b) = toR a * toR b := Matrix.map_mul (f := Rat.castHom ℝ)
lemma commute_lifted_rho {w : matrix_over g ℚ} (h : ∀ u ∈ U, ρ u * w = w * ρ u) {x} (m : x ∈ real_span_lie U) : Commute (toR w) (block_embed ρ ℝ x) :=
  (real_span_le_iff (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (toR w) ∘ₗ block_embed ρ ℝ) (LinearMap.mulRight ℝ (toR w) ∘ₗ block_embed ρ ℝ))).2 (fun u a => by
    change toR w * block_embed ρ ℝ _ = block_embed ρ ℝ _ * toR w
    rw [representation_to_matrix_real, ← toR, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, h u a]) m
def proj_first_component (r : Real D U ρ y τ) : matrix_quadratic_form_bounds.Lie g := { U.map ρ with
  lie_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨_, r.1.1.2.1 a p b q, (r.2.2.2.1 a p).2 b q⟩ }
lemma lifted_rho_in_lie_subalgebra (r : Real D U ρ y τ) {x} (m : x ∈ real_span_lie U) : block_embed ρ ℝ x ∈ matrix_quadratic_form_bounds.real_span_lie (proj_first_component r) :=
  (real_span_le_iff (W := (matrix_quadratic_form_bounds.real_span_lie (proj_first_component r)).comap (block_embed ρ ℝ))).2 (fun u a => Submodule.subset_span ⟨_, ⟨u, a, rfl⟩, (representation_to_matrix_real ρ u).symm⟩) m
lemma commutator_identity_lifted (r : Real D U ρ y τ) {x} (m : x ∈ real_span_lie U) : cast_to_complex τ * block_embed ρ ℝ x - block_embed ρ ℝ x * cast_to_complex τ = (2 : ℝ) • block_embed ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨s, s1, s2⟩ := r.2.2.2.2
  obtain rfl : s = block_embed ρ ℝ := LinearMap.ext fun x => (real_span_le_iff (W := LinearMap.eqLocus s (block_embed ρ ℝ))).2
    (fun u _ => (s1 u).trans (representation_to_matrix_real ρ u).symm) mem_real_span_top
  exact s2 x m
lemma real_data_implies_property (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (r : Real D U ρ y τ) : matrix_quadratic_form_bounds.stewart_theorem_identity (proj_first_component r) τ := by
  have fiber_norm_scaling := ad_real_span_closure r.1.1.2.2
  refine ⟨⟨r.2.1, ?_, ?_⟩, fun W h => ?_⟩
  · rintro _ ⟨a, p, rfl⟩
    exact (r.2.2.2.1 a p).1
  · rintro _ ⟨a, p, rfl⟩
    rw [toR, ← representation_to_matrix_real, commutator_identity_lifted r (coe_mem_real_span p)]
    exact Submodule.smul_mem _ _ (lifted_rho_in_lie_subalgebra r (fiber_norm_scaling _ (coe_mem_real_span p)))
  rintro _ ⟨a, p, rfl⟩
  refine (r.1.2 (U ⊓ W.toSubmodule.comap ρ) (fun a p b q => ⟨r.1.1.2.1 a p.1 b q.1, show ρ _ ∈ W from
    ((r.2.2.2.1 a p.1).2 b q.1).symm ▸ W.lie_mem p.2 q.2⟩) (fun x m => toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 m.1 φ, show ρ _ ∈ W from
      rho_map_compatibility φ x ▸ map_preserves_lie_subspace (h ⟨lifted_rho_in_lie_subalgebra r m.1, ?_⟩) φ⟩) p).2
  have e1 := commutator_identity_lifted r m.1
  have e2 := congrArg ((2 : ℝ) • ·) (commutator_identity_lifted r (fiber_norm_scaling _ m.1))
  have j := ((l1 g).1 τ r.2.1).1
  simp only [smul_sub, ← mul_smul_comm, ← smul_mul_assoc _ _ (cast_to_complex τ), ← e1, ad_y_squared_neg_one r.1.1.1 m.2, map_neg] at e2
  change cast_to_complex τ * block_embed ρ ℝ x + block_embed ρ ℝ x * cast_to_complex τ = 0
  generalize cast_to_complex τ = J, block_embed ρ ℝ x = X at j e2
  have g_inverse_lipschitz : J * X * J = X := smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, j, neg_mul, one_mul, mul_neg, mul_one] at e2
    linear_combination (norm := module) -e2)
  rw [← congrArg (· * J) g_inverse_lipschitz, mul_assoc, j, mul_neg, mul_one, add_neg_cancel]
lemma subalgebra_bound_by_tau (le_H_plus_one_times_pi : F.gram_matrix_determinant) (h : submodule_extension_structure y U ρ τ i) (d : D.shift_deriv U = U) (m : U ≤ D.minimal_sub_object y) : proj_first_component h.re ≤ matrix_quadratic_form_bounds.minimal_sub_object τ := le_sInf fun W w => by
  have r := h.re
  obtain ⟨-, -, ⟨a, a1, a2⟩, implies_E, -⟩ := le_H_plus_one_times_pi D U y r.1.1
  let T := Subalgebra.centralizer ℚ (insert i (ρ '' U))
  let Z := T.toSubmodule ⊓ (Subalgebra.centralizer ℚ (T : Set (matrix_over g ℚ))).toSubmodule
  have cm : ∀ w, (∀ u ∈ U, ρ u * w = w * ρ u) → i * w = w * i → Commute (toR w) ((2⁻¹ : ℝ) • cast_to_complex τ - block_embed ρ ℝ a) := fun w p q =>
    ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h.cast_to_complex a a1 a2) (by
      rintro _ (rfl | rfl)
      exacts [commute_lifted_rho p a1, (toR_preserves_matrix_mul _ _).symm.trans ((congrArg toR q.symm).trans (toR_preserves_matrix_mul _ _))])).smul_right _).sub_right (commute_lifted_rho p a1)
  have commutator_x : ∀ u ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ∀ v ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ρ (ad D.L ℚ u *ᵥ v) ∈ W := fun u p v q => by
    obtain ⟨s, s1, z, integer_matrix_one, e⟩ := Submodule.mem_sup.1 p.2
    obtain ⟨t, t1, z', total_scale, e'⟩ := Submodule.mem_sup.1 q.2
    have := W.lie_mem s1 t1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq e', sub_lie, lie_sub, lie_sub, show ⁅z, z'⁆ = 0 from sub_eq_zero.2 (total_scale.2 z integer_matrix_one.1),
      show ⁅ρ u, z'⁆ = 0 from sub_eq_zero.2 (total_scale.1 _ (.inr ⟨u, p.1, rfl⟩)), show ⁅z, ρ v⁆ = 0 from
        sub_eq_zero.2 (integer_matrix_one.1 _ (.inr ⟨v, q.1, rfl⟩)).symm, sub_zero, sub_zero, sub_zero] at this
    exact ((r.2.2.2.1 u p.1).2 v q.1).symm ▸ this
  have am : a ∈ real_span_lie (U ⊓ (W.toSubmodule ⊔ Z).comap ρ) := toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 a1 φ, by
    change ρ _ ∈ W.toSubmodule ⊔ Z
    rw [← rho_map_compatibility, ← sub_sub_cancel ((2⁻¹ : ℝ) • cast_to_complex τ) (block_embed ρ ℝ a), Matrix.map_sub _ (map_sub φ)]
    refine sub_mem (Submodule.mem_sup_left (map_preserves_lie_subspace (Submodule.smul_mem _ _ w) φ)) (Submodule.mem_sup_right ⟨?_, fun w p =>
      commute_map_rational_counting_bounds_and_lie_subalgebra_lifts (cm w (fun u q => p _ (.inr ⟨u, q, rfl⟩)) (p i (.inl rfl))) φ⟩)
    rintro _ (rfl | ⟨u, q, rfl⟩)
    · exact commute_map_rational_counting_bounds_and_lie_subalgebra_lifts (cm _ (fun u q => (h.im.2.2 u q).symm) rfl) φ
    refine commute_map_rational_counting_bounds_and_lie_subalgebra_lifts (sub_eq_zero.1 ?_) φ
    have e1 := commutator_identity_lifted r (coe_mem_real_span q)
    have e2 : block_embed ρ ℝ (ad D.L ℝ a *ᵥ int_to_rat_coe u) = block_embed ρ ℝ a * toR (ρ u) - toR (ρ u) * block_embed ρ ℝ a :=
      (real_span_le_iff (W := LinearMap.eqLocus (block_embed ρ ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (int_to_rat_coe u) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) ((LinearMap.mulRight ℝ (toR (ρ u)) -
        LinearMap.mulLeft ℝ (toR (ρ u))) ∘ₗ block_embed ρ ℝ))).2 (fun v p => by
          change block_embed ρ ℝ (ad D.L ℝ _ *ᵥ _) = block_embed ρ ℝ _ * _ - _ * block_embed ρ ℝ _
          rw [ad_real_mulVec_coe, representation_to_matrix_real, representation_to_matrix_real, (r.2.2.2.1 v p).2 u q, ← toR, ← toR, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul]
          exact Matrix.map_sub _ Rat.cast_sub _ _) a1
    rw [← sub_add_cancel y a, ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 a2 _ (coe_mem_real_span q), neg_zero, zero_add, e2, representation_to_matrix_real, ← toR] at e1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) -(2⁻¹ : ℝ) • e1⟩
  have le := m.trans (sInf_le (a := U ⊓ (W.toSubmodule ⊔ Z).comap ρ ⊔ D.exists_commute U) ⟨fun x p x' q => by
    obtain ⟨u, u1, c, c1, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 q
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, mem_iff_ad_zero.1 c2 u u1.1, ad_antisymmetric_simultaneous_diagonalization_lie c v, mem_iff_ad_zero.1 c1 v v1.1, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup ⟨r.1.1.2.1 u u1.1 v v1.1, Submodule.mem_sup_left (commutator_x u u1 v v1)⟩ (implies_E.2.1 c c1 c' c2), by
      rw [real_span_sup, ← add_sub_cancel a y]; exact Submodule.add_mem_sup am a2⟩)
  rintro _ ⟨x, p, rfl⟩
  refine (d.ge.trans (Submodule.span_le (p := W.toSubmodule.comap ρ).2 ?_)) p
  rintro _ ⟨x, p, x', q, rfl⟩
  obtain ⟨u, u1, c, c1, e⟩ := Submodule.mem_sup.1 (le p)
  obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 (le q)
  rw [mulVec_add, mem_iff_ad_zero.1 c2 x p, add_zero, ← e, ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie c v, mem_iff_ad_zero.1 c1 v v1.1, neg_zero, add_zero]
  exact commutator_x u u1 v v1

lemma theta_image_set {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℚ (κ → ℚ)) : ∃ P : Matrix κ κ ℤ,
    (∀ a, (fun k => ((P *ᵥ a) k : ℚ)) ∈ V) ∧ ∀ a : κ → ℤ, (fun k => (a k : ℚ)) ∈ V → P *ᵥ a = a := by
  let f := V.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft κ
  have : IsAddTorsionFree ((κ → ℚ) ⧸ V) := .of_module_rat _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun a => (Submodule.Quotient.mk_eq_zero V).1 (show f _ = 0 from ?_),
    fun a m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext ((Submodule.Quotient.mk_eq_zero V).2 m))).trans (map_zero s))
def bounded_integrality_implies_subring (R : Type) [CommRing R] (a : vec_2 n ℤ) : vec_2 n R := Int.castRingHom R ∘ a
lemma lift_commutes_with_ring_homomorphism {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : vec_2 n ℤ) : f ∘ bounded_integrality_implies_subring R a = bounded_integrality_implies_subring R' a :=
  funext fun _ => map_intCast f _
lemma lift_to_complex_matches_coe (a : vec_2 n ℤ) : unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a)) = bounded_integrality_implies_subring ℂ a := funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, bounded_integrality_implies_subring]
lemma submodule_leq_iff_on_integer_tuples {U : nat_le_mul_class n} {W : Submodule ℂ (vec_2 n ℂ)} : cons_bit U ≤ W ↔ ∀ a, cast_vec_int_to_rat a ∈ U → bounded_integrality_implies_subring ℂ a ∈ W :=
  ⟨fun h a m => h (Submodule.subset_span ⟨_, m, lift_to_complex_matches_coe a⟩), fun h => span_le_iff fun x m => by
    obtain ⟨d, a, -, d0, e, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors x x
    have := h a (e ▸ U.smul_mem _ m)
    rwa [← lift_to_complex_matches_coe, e, show unit_conjugate (int_to_rat_coe ((d : ℚ) • x)) = (d : ℂ) • unit_conjugate (int_to_rat_coe x) from funext fun i => by simp [unit_conjugate, int_to_rat_coe],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this⟩

def bounded_chart_structure (k : vector_field_and_frame_conditions) : Subgroup fixed_weight_structure := ⟨⟨⟨{σ | ∀ a ∈ k, σ a = a}, fun {σ _} p q a m => (congrArg σ (q a m)).trans (p a m)⟩,
  fun _ _ => rfl⟩, fun {σ} p a m => σ.symm_apply_eq.2 (p a m).symm⟩
def involutive_structure {k : vector_field_and_frame_conditions} (H : Subgroup (bounded_chart_structure k)) (k' : vector_field_and_frame_conditions) : Prop := FiniteDimensional ℚ k' ∧ ∀ σ : bounded_chart_structure k, σ.1 ∈ bounded_chart_structure k' → σ ∈ H
open Polynomial in
lemma exists_bounded_degree_compatible_extension (f1 : bilinear_form_shift_operator.solve_linear_system) {k k₁ : vector_field_and_frame_conditions} [FiniteDimensional ℚ k] {H : Subgroup (bounded_chart_structure k)} (h0 : H.index ≠ 0) (c : involutive_structure H k₁) :
    ∃ k', k ≤ k' ∧ involutive_structure H k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * H.index := by
  classical
  have := c.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ k₁
  have pr : ∀ σ : fixed_weight_structure, σ a = a → σ ∈ bounded_chart_structure k₁ := fun σ e b m => by
    have : ∀ b ∈ IntermediateField.adjoin ℚ {a}, σ b.1 = b.1 := fun b m => by
      induction m using IntermediateField.adjoin_induction with
      | mem x h => exact h ▸ e
      | algebraMap x => simp
      | add x y _ _ p q => simp [p, q]
      | inv x _ p => simp [p]
      | mul x y _ _ p q => simp [p, q]
    exact this ⟨b, m⟩ (ha.ge trivial)
  obtain ⟨T, hT⟩ := (((minpoly ℚ a).rootSet_finite ℂ).subset (t := Set.range fun σ : H => σ.1.1 a) (by
    rintro _ ⟨σ, rfl⟩
    exact mem_rootSet.2 ⟨minpoly.ne_zero (.of_finite ℚ a), (aeval_algHom_apply (σ.1.1.toRingHom.toRatAlgHom.comp k₁.val) _ _).trans
      (by rw [minpoly.aeval, map_zero])⟩)).exists_finset
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ t ∈ T, (X - C t) := ⟨_, rfl⟩
  have fx : ∀ σ ∈ H, ∀ j, σ.1 (p.coeff j) = p.coeff j := fun σ m j => (coeff_map σ.1.toRingHom j).symm.trans (congrArg (coeff · j) (by
    have k : ∀ σ ∈ H, ∀ t ∈ T, σ.1 t ∈ T := fun σ m t q => ((hT t).1 q).elim fun s e => (hT _).2 ⟨(⟨σ, m⟩ : H) * s, congrArg σ.1 e⟩
    rw [hp, Polynomial.map_prod]
    exact Finset.prod_bij' (fun t _ => σ.1 t) (fun t _ => σ⁻¹.1 t) (k σ m) (k _ (inv_mem m)) (fun t _ => σ.1.symm_apply_apply t)
      (fun t _ => σ.1.apply_symm_apply t) fun t _ => by simp))
  have := Subgroup.fintypeOfIndexNeZero h0
  obtain ⟨k', f, le, d, m⟩ := f1 k _ (fun j : p.support => p.coeff j) (Finset.univ.image fun (q : bounded_chart_structure k ⧸ H) j => q.out.1 (p.coeff j))
    fun σ s => Finset.mem_image.2 ⟨(⟨σ, s⟩ : bounded_chart_structure k), Finset.mem_univ _, funext fun j => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, s⟩
      exact e ▸ congrArg σ (fx _ h.2 j)⟩
  refine ⟨k', le, ⟨f, fun σ s => ?_⟩, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm))⟩
  have e : p.map σ.1.toRingHom = p := Polynomial.ext fun j => (coeff_map _ j).trans (by
    by_cases z : j ∈ p.support
    exacts [s _ (m ⟨j, z⟩), by rw [notMem_support_iff.1 z, map_zero]])
  have r : ∀ z, p.eval z = 0 ↔ z ∈ T := fun z => by simp [hp, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨h, e'⟩ := (hT _).1 ((r (σ.1 a)).1 (e ▸ (eval_map_apply σ.1.toRingHom _).trans (by rw [(r a).2 ((hT a).2 ⟨1, rfl⟩), map_zero])))
  exact (H.mul_mem_cancel_left (inv_mem h.2)).1 (c.2 _ (pr _ (h.1.1.symm_apply_eq.2 e'.symm)))

section
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
variable (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) {σ : fixed_weight_structure} {v w : ℕ → matrix_over g ℤ}
include l1 choice_q_H_pi_bound
lemma evaluation_agreement_at_large_n (m : is_Galois_equivariant_pair σ τ τ v) (m' : is_Galois_equivariant_pair σ τ τ w) (c : approx_mod_integer 3 (v 3) 1) (c' : approx_mod_integer 3 (w 3) 1) {N : ℕ} (triangular_action_conditions : 0 < N) :
    gamma_existence_2 N (w N) = gamma_existence_2 N (v N) := by
  obtain ⟨β, b, ⟨d, A, B, d0, hA, hB, l⟩, e⟩ := torus_fourier_theta_series.automorphism_symplectic_coherence_torus_fourier_theta_series l1 choice_q_H_pi_bound g σ τ τ τ v w 1 (one_mem _) m (by rwa [((choice_q_H_pi_bound g).2.2.1 τ).1])
  obtain ⟨u, m₁, o⟩ := (torus_fourier_theta_series.automorphism_inverse_symplectic_torus_fourier_theta_series l1 g σ τ τ v m).1
  obtain rfl : A = (d : ℤ) • 1 := torus_fourier_theta_series.intEmbed_injective (by rw [hA, torus_fourier_theta_series.int_to_rat_smul, omega_is_good, Matrix.map_one _ rfl rfl, Int.cast_natCast])
  have o' : ∀ N, 0 < N → gamma_existence_2 N (u N) * gamma_existence_2 N (v N) = 1 := fun N p => by rw [← map_mul, equiv_iff_mod_n_matrix_eq.1 (o N p), map_one]
  choose B' e1 e2 using fun a b => transfer_structure_congruence.modular_matrix_reduction.theta_image_set (f := fun N => (w N * u N) a b) (c := B a b) (fun N N' p q => equiv_iff_mod_n_matrix_eq.2 (by
    rw [map_mul, map_mul, equiv_iff_mod_n_matrix_eq.1 (m'.galois_equivariant_pair_implies_approx_sequence N N' p q), equiv_iff_mod_n_matrix_eq.1 (m₁.galois_equivariant_pair_implies_approx_sequence N N' p q)]) a b) (Nat.cast_ne_zero.2 d0.ne') fun N p =>
      (equiv_iff_mod_n_matrix_eq (A := (d : ℤ) • (w N * u N))).2 (by
        rw [← smul_mul_assoc, ← mul_one (w N), ← mul_smul_comm, map_mul, equiv_iff_mod_n_matrix_eq.1 (l N p), map_mul, mul_assoc,
          mul_eq_one_comm.1 (o' N p), mul_one]) a b
  have g_inverse_lipschitz : ∀ N, 0 < N → gamma_existence_2 N (w N) = gamma_existence_2 N (of B') * gamma_existence_2 N (v N) := fun N p => by
    rw [← (equiv_iff_mod_n_matrix_eq (A := w N * u N) (B := of B')).1 fun a b => e2 a b N p, map_mul, mul_assoc, o' N p, mul_one]
  have eventually_property_c_at_top := g_inverse_lipschitz 3 three_pos
  rw [equiv_iff_mod_n_matrix_eq.1 c, equiv_iff_mod_n_matrix_eq.1 c', ← map_mul, mul_one] at eventually_property_c_at_top
  choose T hT using equiv_iff_mod_n_matrix_eq.2 eventually_property_c_at_top.symm
  obtain rfl : β = omega_is_good (of B') := smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') (hB.symm.trans
    ((congrArg omega_is_good (Matrix.ext e1)).trans (torus_fourier_theta_series.int_to_rat_smul d (of B'))))
  have bounded_height_and_index_main_implication : toR (omega_is_good (of B')) = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun a b => by
    refine ((Rat.cast_intCast _).trans (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT a b)))).trans ?_
    simp [one_apply]
  have z := _root_.automorphic_forms.integer_matrix_properties.level3_element_fixes_z ((l1 g).1 τ m.src).2.2.1 (of T) (by
    have k := congrArg toR (SymplecticGroup.mem_iff'.1 b)
    have k' := (torus_fourier_theta_series.equivariance_of_embedding choice_q_H_pi_bound b m.src).2
    rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul, show toR (J (Fin g) ℚ) = J (Fin g) ℝ from Matrix.ext (by
      rintro (a | a) (b | b) <;> simp [J, toR, one_apply, apply_ite (Rat.cast : ℚ → ℝ)])] at k
    rw [← e] at k'
    rw [← bounded_height_and_index_main_implication, matrix_quadratic_form_bounds.neg_j_times_tau, neg_mul, mul_neg, mul_assoc, ← k', ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * cast_to_complex τ)) k)
  rw [g_inverse_lipschitz N triangular_action_conditions, show of B' = 1 from sub_eq_zero.1 (Matrix.ext fun a b => (hT a b).trans
    ((congrArg (_ * ·) (congrFun (congrFun z a) b)).trans (mul_zero _))), map_one, one_mul]
open IntermediateField in
lemma exists_extension_with_coprime_evaluation (base : matrix_quadratic_form_bounds.divisibility_base_property) (a1 : self_referential_minimal_divisor) (fourier_transform_sum_b_identity : standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) {k : E.vector_field_and_frame_conditions} (o : Over k τ) {N : ℕ} (triangular_action_conditions : 0 < N) :
    ∃ k' : E.vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ ∀ σ ∈ bounded_chart_structure k', ∃ v, is_Galois_equivariant_pair σ τ τ v ∧ approx_mod_integer 3 (v 3) 1 ∧ approx_mod_integer N (v N) 1 := by
  obtain ⟨M₀, h0, H⟩ := and_of_null_sets (base g 1 one_pos) (tale_specialization_property choice_q_H_pi_bound base a1 (torus_fourier_theta_series.automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound) fourier_transform_sum_b_identity c2 g)
  have hM : 0 < 3 * N * M₀ := by positivity
  obtain ⟨⟨-, 𝒯, b⟩, eta2_over_eta3_cubed⟩ := H _ hM (dvd_mul_left _ _)
  have d := dvd_mul_right (3 * N) M₀
  generalize 3 * N * M₀ = M at *
  obtain ⟨C, opaque_implication_3⟩ := finite_rank_bound_integer_matrix_properties choice_q_H_pi_bound fourier_transform_sum_b_identity f1 b hM
  have := adjoin.finiteDimensional (((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top (A := ℚ))
  have := o.1
  obtain ⟨k₁, -, b, -⟩ := opaque_implication_3 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => (o.2 σ fun a m => s a (le_sup_right (b := k) m)).elim fun v x => ⟨τ, v, 1, x, Finset.mem_singleton.2 (by
      rw [(choice_q_H_pi_bound g).1]; exact (congrArg (mobius_transform_matrix_quadratic_form_bounds · τ) (Matrix.map_one _ rfl rfl)).trans ((choice_q_H_pi_bound g).2.2.1 τ).1)⟩
  refine ⟨k₁, b.2.1, fun σ s => (eta2_over_eta3_cubed τ k₁ σ b s).imp fun v x => ?_⟩
  have k := fun N d => equiv_iff_mod_n_matrix_eq.2 ((equiv_iff_mod_n_matrix_eq.1 (x.1.galois_equivariant_pair_implies_approx_sequence N M hM d)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd d x.2)))
  exact ⟨x.1, k _ ((dvd_mul_right _ _).trans d), k _ ((dvd_mul_left _ _).trans d)⟩
end

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
