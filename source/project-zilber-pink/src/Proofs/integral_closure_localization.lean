import Proofs.diophantine_field_automorphism
import Proofs.integral_matrix_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded Subring

section
variable {F : Type} [Field F] {S S' : Subring F} {a h : F}
theorem is_integral_map {F' : Type} [CommRing F'] {T : Subring F'} (e : F →+* F') (l : ∀ s ∈ S, IsIntegral T (e s)) (i : IsIntegral S a) :
    IsIntegral T (e a) :=
  isIntegral_trans (A := integralClosure T F') _
    (i.map_of_comp_eq ((e.comp S.subtype).codRestrict (integralClosure T F') fun s => l _ s.2) e rfl)
theorem integral_implies_mem_R (m : a ∈ S) : IsIntegral S a := isIntegral_algebraMap (x := (⟨a, m⟩ : S))
theorem is_integral_mono_integral_extension_automorphism (l : S ≤ S') (i : IsIntegral S a) : IsIntegral S' a := is_integral_map (.id F) (fun _ m => integral_implies_mem_R (l m)) i
def alpha_mul_w_zero (S : Subring F) (h : F) (m : h ∈ S) : Subring F where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem (pow_mem m k) u) (mul_mem (pow_mem m n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
theorem subring_le_integral_closure_integral_extension_automorphism (m : h ∈ S) : S ≤ alpha_mul_w_zero S h m := fun a u => ⟨0, by simpa using u⟩
theorem inverse_in_integral_closure (m : h ∈ S) : h⁻¹ ∈ alpha_mul_w_zero S h m := ⟨1, by rcases eq_or_ne h 0 with rfl | n <;> simp [*]⟩
theorem localization_le_of_inverse_in (m : h ∈ S) (n : h ≠ 0) (l : S ≤ S') (i : h⁻¹ ∈ S') : alpha_mul_w_zero S h m ≤ S' := fun a ⟨k, u⟩ => by
  simpa [n] using mul_mem (pow_mem i k) (l u)
theorem localization_eq_implies_le (m : h ∈ S) (n : h ≠ 0) (e : S' = alpha_mul_w_zero S h m) (l : S ≤ S') :
    letI := (inclusion l).toAlgebra; IsLocalization.Away (⟨h, m⟩ : S) S' := by
  subst e
  letI := (inclusion l).toAlgebra
  exact IsLocalization.Away.mk _ (.of_mul_eq_one ⟨h⁻¹, inverse_in_integral_closure m⟩ (Subtype.ext (mul_inv_cancel₀ n)))
    (fun ⟨a, k, u⟩ => ⟨k, ⟨_, u⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
theorem localization_inclusion_etale (m : h ∈ S) (n : h ≠ 0) (e : S' = alpha_mul_w_zero S h m) (l : S ≤ S') : (inclusion l).Etale := by
  letI := (inclusion l).toAlgebra
  haveI := localization_eq_implies_le m n e l
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (⟨h, m⟩ : S))
theorem localization_ring_hom_extension_integral_extension_automorphism (m : h ∈ S) (n : h ≠ 0) (e : S' = alpha_mul_w_zero S h m) (l : S ≤ S') {R : Type} [CommRing R] (μ : S →+* R) (u : IsUnit (μ ⟨h, m⟩)) :
    ∃ ν : S' →+* R, ν.comp (inclusion l) = μ := by
  letI := (inclusion l).toAlgebra
  haveI := localization_eq_implies_le m n e l
  exact ⟨_, IsLocalization.Away.lift_comp _ u⟩
theorem integral_clearing_denominator_integral_extension_automorphism (m : h ∈ S) (i : IsIntegral (alpha_mul_w_zero S h m) a) : ∃ n : ℕ, IsIntegral S (h ^ n * a) := by
  rcases eq_or_ne h 0 with rfl | n
  · exact ⟨1, by simpa using isIntegral_zero⟩
  letI := (inclusion (subring_le_integral_closure_integral_extension_automorphism m)).toAlgebra
  haveI := localization_eq_implies_le m n rfl (subring_le_integral_closure_integral_extension_automorphism m)
  haveI : IsScalarTower S (alpha_mul_w_zero S h m) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, k, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨h, m⟩ : S)) a
  exact ⟨k, u⟩
theorem sup_ring_hom_unique {R : Type} [CommRing R] {μ ν : ↥(S ⊔ S') →+* R} (e : μ.comp (inclusion le_sup_left) = ν.comp (inclusion le_sup_left))
    (e' : μ.comp (inclusion le_sup_right) = ν.comp (inclusion le_sup_right)) : μ = ν := RingHom.ext fun ⟨a, m⟩ => by
  have : S ⊔ S' ≤ (μ.eqLocus ν).map (S ⊔ S').subtype := sup_le (fun b u => ⟨_, RingHom.congr_fun e ⟨b, u⟩, rfl⟩)
    fun b u => ⟨_, RingHom.congr_fun e' ⟨b, u⟩, rfl⟩
  obtain ⟨b, u, rfl⟩ := this m
  exact u
theorem ring_hom_unique_on_closure {R : Type} [CommRing R] {s : Set F} (e : S = closure s) {μ ν : S →+* R} (u : ∀ a : S, a.1 ∈ s → μ a = ν a) : μ = ν :=
  RingHom.ext fun ⟨a, m⟩ => by
    subst e
    obtain ⟨b, u, rfl⟩ := (closure_le (t := (μ.eqLocus ν).map (closure s).subtype)).2 (fun b k => ⟨⟨b, subset_closure k⟩, u _ k, rfl⟩) m
    exact u
variable [Algebra algebraic_closure_Q_in_C F] {O O' : Subring ℂ}
theorem mem_span_iff_algebra_map : a ∈ ring_hom_agreement_on_vanishing_elements F O ↔ ∃ c : algebraic_closure_Q_in_C, c.1 ∈ O ∧ algebraMap algebraic_closure_Q_in_C F c = a := Iff.rfl
theorem coeq_mem_span {c : algebraic_closure_Q_in_C} (m : c.1 ∈ O) : algebraMap algebraic_closure_Q_in_C F c ∈ ring_hom_agreement_on_vanishing_elements F O := ⟨c, m, rfl⟩
theorem integral_closure_monotone_integral_extension_automorphism (l : O ≤ O') : ring_hom_agreement_on_vanishing_elements F O ≤ ring_hom_agreement_on_vanishing_elements F O' := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
theorem integral_closure_le_of_mem (l : ∀ c : algebraic_closure_Q_in_C, c.1 ∈ O → algebraMap algebraic_closure_Q_in_C F c ∈ S) : ring_hom_agreement_on_vanishing_elements F O ≤ S := fun _ ⟨c, m, e⟩ => e ▸ l c m
end
def e_is_idempotent (σ : ℂ ≃+* ℂ) (c : algebraic_closure_Q_in_C) : algebraic_closure_Q_in_C := ⟨σ c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)⟩
theorem three_is_positive_and_divisible_by_three : chain_threshold_structure 3 := ⟨three_pos, dvd_rfl⟩

namespace arithmetic_data_bundle_integral_extension_automorphism
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a b : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' d d' : ℕ} {α β : sq_matrix D.n ℚ} {i i' : Fin (C.r 3)} {j j' : Fin W.n} {γ : gl_int D.n}
instance : CharZero W.F := (algebraMap algebraic_closure_Q_in_C W.F).charZero_iff (algebraMap algebraic_closure_Q_in_C W.F).injective |>.1 inferInstance
theorem set_indicator_representation.lift_zero_mem (h : W.set_indicator_representation y a z) : a ∈ W.L y := h.2.1
theorem rel_exists_ev (m : y ∈ D.X) (a : W.L y) : W.set_indicator_representation y a (W.ev y a) := ⟨m, a.2, rfl⟩
theorem set_indicator_representation.is_lift_unique (h : W.set_indicator_representation y a z) (h' : W.set_indicator_representation y a z') : z = z' := h.2.2.symm.trans h'.2.2
theorem set_indicator_representation.add (h : W.set_indicator_representation y a z) (h' : W.set_indicator_representation y b z') : W.set_indicator_representation y (a + b) (z + z') :=
  ⟨h.1, add_mem h.lift_zero_mem h'.lift_zero_mem, (map_add _ (⟨a, h.lift_zero_mem⟩ : W.L y) ⟨b, h'.lift_zero_mem⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem set_indicator_representation.mul (h : W.set_indicator_representation y a z) (h' : W.set_indicator_representation y b z') : W.set_indicator_representation y (a * b) (z * z') :=
  ⟨h.1, mul_mem h.lift_zero_mem h'.lift_zero_mem, (map_mul _ (⟨a, h.lift_zero_mem⟩ : W.L y) ⟨b, h'.lift_zero_mem⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem set_indicator_representation.neg_2 (h : W.set_indicator_representation y a z) : W.set_indicator_representation y (-a) (-z) := ⟨h.1, neg_mem h.lift_zero_mem, (map_neg _ (⟨a, h.lift_zero_mem⟩ : W.L y)).trans (by rw [h.2.2])⟩
theorem set_indicator_representation.sub_2 (h : W.set_indicator_representation y a z) (h' : W.set_indicator_representation y b z') : W.set_indicator_representation y (a - b) (z - z') := by simpa only [sub_eq_add_neg] using h.add h'.neg_2
theorem cong_app_one (m : y ∈ D.X) : W.set_indicator_representation y 1 1 := ⟨m, one_mem _, map_one _⟩
theorem cong_app_zero (m : y ∈ D.X) : W.set_indicator_representation y 0 0 := ⟨m, zero_mem _, map_zero _⟩
theorem cong_app_nat (m : y ∈ D.X) (n : ℕ) : W.set_indicator_representation y n n := ⟨m, natCast_mem _ n, map_natCast (W.ev y) n⟩
theorem set_indicator_representation.pow (h : W.set_indicator_representation y a z) (n : ℕ) : W.set_indicator_representation y (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using cong_app_one h.1
  | succ n u => simpa only [pow_succ] using u.mul h
theorem cong_app_finset_sum {ι : Type} (m : y ∈ D.X) (t : Finset ι) {a : ι → W.F} {z : ι → ℂ} (h : ∀ i ∈ t, W.set_indicator_representation y (a i) (z i)) :
    W.set_indicator_representation y (∑ i ∈ t, a i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using cong_app_zero m
  | insert a t n u => simpa only [Finset.sum_insert n] using (h a (by simp)).add (u fun i k => h i (by simp [k]))
theorem set_indicator_representation.spectrum_ncard (h : W.set_indicator_representation y a z) (n : a ≠ 0) (i : a⁻¹ ∈ W.L y) : z ≠ 0 := fun e => by
  have := (h.mul (rel_exists_ev h.1 ⟨_, i⟩)).is_lift_unique (mul_inv_cancel₀ n ▸ cong_app_one h.1)
  simp [e] at this
theorem set_indicator_representation.int (h : W.set_indicator_representation y a z) {V : ValuationSubring ℂ} (l : ∀ s ∈ S, ∃ z ∈ V, W.set_indicator_representation y s z) (i : a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 S) : z ∈ V := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.lift_zero_mem
  letI := (inclusion le).toAlgebra
  haveI : IsScalarTower S (W.L y) W.F := .of_algebraMap_eq fun _ => rfl
  have k : IsIntegral S (⟨a, h.lift_zero_mem⟩ : W.L y) := (isIntegral_algebraMap_iff (A := W.L y) (B := W.F)).1 i
  have k := k.map_of_comp_eq (((W.ev y).comp (inclusion le)).codRestrict V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m) (W.ev y) rfl
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 k
  exact h.2.2 ▸ e ▸ w.2
section
variable {ε ε' : S →+* ℂ}
theorem triplet_structure.lift_zero_mem (h : W.triplet_structure y ε) : y ∈ D.X := (h 1).1
theorem triplet_structure.le (h : W.triplet_structure y ε) : S ≤ W.L y := fun a m => (h ⟨a, m⟩).lift_zero_mem
theorem exists_shift_adjusting (m : y ∈ D.X) (l : S ≤ W.L y) : W.triplet_structure y ((W.ev y).comp (inclusion l)) := fun a => ⟨m, l a.2, rfl⟩
theorem triplet_structure.is_lift_unique (h : W.triplet_structure y ε) (h' : W.triplet_structure y ε') : ε = ε' := RingHom.ext fun a => (h a).is_lift_unique (h' a)
theorem triplet_structure.lift_zmod_equidistribution_approximation (h : W.triplet_structure y ε) (l : S' ≤ S) : W.triplet_structure y (ε.comp (inclusion l)) := fun a => h ⟨a, l a.2⟩
theorem triplet_structure.height_sup_le_bounded_arithmetic_instances_3 {ε : ↥(S ⊔ S') →+* ℂ} (h : W.triplet_structure y (ε.comp (inclusion le_sup_left))) (h' : W.triplet_structure y (ε.comp (inclusion le_sup_right))) :
    W.triplet_structure y ε := by
  have k := exists_shift_adjusting h.lift_zero_mem (sup_le h.le h'.le)
  rwa [sup_ring_hom_unique ((k.lift_zmod_equidistribution_approximation _).is_lift_unique h) ((k.lift_zmod_equidistribution_approximation _).is_lift_unique h')] at k
theorem weierstrass_hyp_of_dense {t : Set W.F} (e : S = closure t) (m : y ∈ D.X) (h : ∀ a : S, a.1 ∈ t → W.set_indicator_representation y a (ε a)) : W.triplet_structure y ε := by
  have k := exists_shift_adjusting m (e.le.trans (closure_le.2 fun a u => (h ⟨a, e.ge (subset_closure u)⟩ u).lift_zero_mem))
  rwa [ring_hom_unique_on_closure e fun a u => (k a).is_lift_unique (h a u)] at k
theorem weierstrass_hyp_of_approximation {p : ℕ} (v : transcendental_witness p) (l : ∀ s ∈ S, ∃ z ∈ v.V, W.set_indicator_representation y s z) : ∃ ε : S →+* v.V, W.triplet_structure y (orbit_embedding v ε) := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.lift_zero_mem
  obtain ⟨_, _, u⟩ := l 1 (one_mem _)
  exact ⟨((W.ev y).comp (inclusion le)).codRestrict v.V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m, exists_shift_adjusting u.1 le⟩
def NonnegMulHom (W : arithmetic_data_bundle_integral_extension_automorphism D C s K) (y : vec_2 D.n ℝ) (O : Subring ℂ) : Subring W.F := (O.comap (W.ev y)).map (W.L y).subtype
theorem mem_integral_closure_subring_iff (m : y ∈ D.X) : a ∈ W.NonnegMulHom y O ↔ ∃ z ∈ O, W.set_indicator_representation y a z :=
  ⟨fun ⟨b, u, e⟩ => ⟨_, u, e ▸ rel_exists_ev m b⟩, fun ⟨_, u, h⟩ => ⟨⟨a, h.lift_zero_mem⟩, (congrArg (· ∈ O) h.2.2).mpr u, rfl⟩⟩
end
theorem mem_integral_closure_iff_is_integral_valuation_subring_equivalence : a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 S ↔ IsIntegral S a := Iff.rfl
theorem subset_integral_closure : S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 S := fun _ => integral_implies_mem_R
theorem integral_closure_monotone_valuation_subring_equivalence (l : S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 S') : W.integral_closure_subring_valuation_subring_equivalence_2 S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 S' := fun _ => is_integral_map (.id _) l
theorem integral_closure_monotone_of_subset (l : S ≤ S') : W.integral_closure_subring_valuation_subring_equivalence_2 S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 S' := integral_closure_monotone_valuation_subring_equivalence (l.trans subset_integral_closure)
theorem integral_closure_ring_hom_image (e : W.F →+* W.F) (l : ∀ s ∈ S, e s ∈ W.integral_closure_subring_valuation_subring_equivalence_2 S') (i : a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 S) : e a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 S' := is_integral_map e l i
theorem integral_closure_le_adjoin_valuation_subring_equivalence (m : b ∈ W.integral_closure_subring_valuation_subring_equivalence_2 S') (l : S ≤ alpha_mul_w_zero _ b m) : W.integral_closure_subring_valuation_subring_equivalence_2 S ≤ alpha_mul_w_zero _ b m := fun _ i =>
  let ⟨n, u⟩ := integral_clearing_denominator_integral_extension_automorphism m (is_integral_mono_integral_extension_automorphism l i); ⟨n, integral_closure_monotone_valuation_subring_equivalence le_rfl u⟩
theorem invariant_characterization : a ∈ W.OpSubgroupStructure M ↔ ∀ γ ∈ D.tag_of M, W.π (map_int_to_rat γ.1) a = a := by simp [OpSubgroupStructure, mem_iInf]
theorem fixed_field_antitone (l : M ∣ M') : W.OpSubgroupStructure M ≤ W.OpSubgroupStructure M' := fun _ u => invariant_characterization.2 fun γ m => invariant_characterization.1 u γ (set_antitone_in_M l m)
theorem fixed_field_inv_closed (h : a ∈ W.OpSubgroupStructure M) : a⁻¹ ∈ W.OpSubgroupStructure M := invariant_characterization.2 fun γ m => by rw [map_inv₀, invariant_characterization.1 h γ m]
theorem base_ring_in_fixed_field : ring_hom_agreement_on_vanishing_elements W.F O ≤ W.OpSubgroupStructure M := integral_closure_le_of_mem fun c _ => invariant_characterization.2 fun _ _ => AlgEquiv.commutes _ c
theorem f_i_l_in_Z_O_i (l : Fin (C.r 3)) : W.f i l ∈ W.Z O i := le_sup_right (a := ring_hom_agreement_on_vanishing_elements W.F O) (subset_closure ⟨l, rfl⟩)
theorem Z_O_i_le_S (h : ring_hom_agreement_on_vanishing_elements W.F O ≤ S) (h' : ∀ l, W.f i l ∈ S) : W.Z O i ≤ S := sup_le h (closure_le.2 (Set.range_subset_iff.2 h'))
theorem Z_O_i_monotone {O' : Subring ℂ} (l : O ≤ O') : W.Z O i ≤ W.Z O' i := sup_le_sup_right (integral_closure_monotone_integral_extension_automorphism l) _
theorem generating_mul (n : W.ζ 1 i' ≠ 0) (a : W.F) : W.f i i' * (a / W.ζ 1 i') = a / W.ζ 1 i := by unfold f; field_simp
theorem epsilon_ratio_multiplicative (h : a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i)) (i' : Fin (C.r 3)) : ∃ n : ℕ, W.f i' i ^ n * a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i') := by
  refine integral_closure_le_adjoin_valuation_subring_equivalence (subset_integral_closure (f_i_l_in_Z_O_i i)) (Z_O_i_le_S ((le_sup_left.trans subset_integral_closure).trans (subring_le_integral_closure_integral_extension_automorphism _)) fun l => ⟨1, subset_integral_closure ?_⟩) h
  rcases eq_or_ne (W.ζ 1 i) 0 with e | n
  · simp [f, e]
  · exact (pow_one (W.f i' i)).symm ▸ (generating_mul n _).symm ▸ f_i_l_in_Z_O_i l
theorem mem_pS_iff_exists_pi : a ∈ W.pS α S ↔ ∃ b ∈ S, W.π α b = a := Iff.rfl
theorem eval2_mv_poly_in_S {x : Fin (C.r 3) → W.F} (h : ∀ a, W.κ a ∈ S) (h' : ∀ l, x l ∈ S) (P : MvPolynomial _ (𝓞 K)) : eval₂ W.κ x P ∈ S :=
  eval₂_mem (fun _ _ => h _) h'

variable {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N)
include A
namespace main_axioms_valuation_subring_equivalence
theorem equiv_algebraMap (m : y ∈ D.X) (c : algebraic_closure_Q_in_C) : W.set_indicator_representation y (algebraMap _ _ c) c := (A.loc y m).1 c
theorem action_preserves_membership (h : W.set_indicator_representation y a z) (n : z ≠ 0) : W.set_indicator_representation y a⁻¹ z⁻¹ := by
  have k := rel_exists_ev h.1 ⟨_, (A.loc y h.1).2 ⟨a, h.lift_zero_mem⟩ (h.2.2.trans_ne n)⟩
  have a0 : a ≠ 0 := fun e => n (h.is_lift_unique (e ▸ cong_app_zero h.1))
  have e := h.mul k
  rw [mul_inv_cancel₀ a0] at e
  exact eq_inv_of_mul_eq_one_right (e.is_lift_unique (cong_app_one h.1)) ▸ k
theorem bounded_div_instance (h : W.set_indicator_representation y a z) (h' : W.set_indicator_representation y b z') (n : z' ≠ 0) : W.set_indicator_representation y (a / b) (z / z') := by
  simpa only [div_eq_mul_inv] using h.mul (A.action_preserves_membership h' n)
theorem ext' (E : Finset W.F) (h : ∀ y z z', (∀ e ∈ E, ∃ w, W.set_indicator_representation y e w ∧ (w = 0 → e = 0)) → W.set_indicator_representation y a z → W.set_indicator_representation y b z' → z = z') :
    a = b := by
  classical
  obtain ⟨y, -, k⟩ := A.den (E ∪ {a, b, a - b})
  obtain ⟨z, u, -⟩ := k a (by simp)
  obtain ⟨z', u', -⟩ := k b (by simp)
  obtain ⟨w, e, e'⟩ := k (a - b) (by simp)
  exact sub_eq_zero.1 (e' ((e.is_lift_unique (u.sub_2 u')).trans (sub_eq_zero.2 (h y z z' (fun e m => k e (by simp [m])) u u'))))
theorem ext (h : ∀ y z, W.set_indicator_representation y a z → W.set_indicator_representation y b z) : a = b := A.ext' ∅ fun y z _ _ u u' => (h y z u).is_lift_unique u'
theorem pi_one_eq_id (a : W.F) : W.π 1 a = a := A.ext fun y z u => by simpa only [hom_identity_action] using (A.pull 1 1 positive_d y u.1 a z).1 u
theorem pi_compose (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' β) (a : W.F) : W.π α (W.π β a) = W.π (β * α) a := A.ext fun y z u =>
  (A.pull _ _ (mul_integral_extension_automorphism_3 h' h) y u.1 a z).2 (hom_composition_action β α y ▸ (A.pull _ _ h' _ (action_preserves_X_integral_extension_automorphism h u.1) a z).1 ((A.pull _ _ h y u.1 _ z).1 u))
theorem pi_inv_left_inverse (h : multiplier_structure D D d α) (a : W.F) : W.π α (W.π α⁻¹ a) = a := by rw [A.pi_compose h (inv_integral_extension_automorphism h), left_inv_2 h, A.pi_one_eq_id]
theorem pi_inv_right_inverse (h : multiplier_structure D D d α) (a : W.F) : W.π α⁻¹ (W.π α a) = a := by rw [A.pi_compose (inv_integral_extension_automorphism h) h, right_inv_2 h, A.pi_one_eq_id]
theorem relation_equiv_under_gamma_action (m : γ ∈ D.tag_of M) (k : y ∈ D.X) : W.set_indicator_representation y (W.π (map_int_to_rat γ.1) a) z ↔ W.set_indicator_representation (almost_complex_lattice_automorphic.multiplicative_action_instance γ y) a z :=
  hom_group_action_equiv γ y ▸ A.pull 1 _ (unit_for m) y k a z
theorem relation_preserved_under_gamma_action (m : γ ∈ D.tag_of M) (u : a ∈ W.OpSubgroupStructure M) (h : W.set_indicator_representation y a z) : W.set_indicator_representation (almost_complex_lattice_automorphic.multiplicative_action_instance γ y) a z :=
  (A.relation_equiv_under_gamma_action m h.1).1 ((invariant_characterization.1 u γ m).symm ▸ h)
theorem pi_maps_into_scaled_set (h : multiplier_structure D D d α) (u : a ∈ W.OpSubgroupStructure M) : W.π α a ∈ W.OpSubgroupStructure (M * d ^ 2) := invariant_characterization.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := exists_conjugating_element_integral_extension_automorphism h m
  rw [A.pi_compose (unit_for m) h, e, ← A.pi_compose h (unit_for k), invariant_characterization.1 u δ k]
theorem zeta_invariant_under_gamma (m : γ ∈ D.tag_of 3) : W.ζ (map_int_to_rat γ.1) = W.ζ 1 := by simpa using (A.cocycle_property 1 1 1 1 positive_d positive_d).2 γ m
theorem pi_of_f_equals_zeta_ratio (h : multiplier_structure D D d α) (i l : Fin (C.r 3)) : W.π α (W.f i l) = W.ζ α l / W.ζ α i := by
  simpa only [one_mul, f] using (A.cocycle_property d α 1 1 h positive_d).1 i l
theorem zeta_ratio_in_scaled_set (h : multiplier_structure D D d α) (i l : Fin (C.r 3)) : W.ζ α l / W.ζ 1 i ∈ W.OpSubgroupStructure (3 * d ^ 2) := invariant_characterization.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := exists_conjugating_element_integral_extension_automorphism h m
  rw [(A.cocycle_property _ _ _ _ (unit_for m) h).1, e, (A.cocycle_property _ _ _ _ h h).2 δ k, A.zeta_invariant_under_gamma (set_antitone_in_M (dvd_mul_right _ _) m)]
theorem f_in_when_three_divides (h : 3 ∣ M) (i l : Fin (C.r 3)) : W.f i l ∈ W.OpSubgroupStructure M := fixed_field_antitone h (A.zeta_ratio_in_scaled_set positive_d i l)
theorem Z_leq_B_when_three_divides (h : 3 ∣ M) : W.Z O i ≤ W.B O M i := le_inf (Z_O_i_le_S base_ring_in_fixed_field (A.f_in_when_three_divides h i)) subset_integral_closure
theorem entropy_bound_function (a : 𝓞 K) : ∃ c : algebraic_closure_Q_in_C, c.1 = (a : K) ∧ IsIntegral ℤ c.1 ∧ W.κ a = algebraMap _ _ c := by
  have i : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  exact ⟨⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩, rfl, i, A.fin.2.2.2 a _ rfl⟩
theorem relation_kappa_a (m : y ∈ D.X) (a : 𝓞 K) : W.set_indicator_representation y (W.κ a) (a : K) := let ⟨c, e, _, u⟩ := A.entropy_bound_function a; e ▸ u ▸ A.equiv_algebraMap m c
theorem kappa_in_valuation_subring_image (V : ValuationSubring ℂ) (a : 𝓞 K) : W.κ a ∈ ring_hom_agreement_on_vanishing_elements W.F V.toSubring := by
  obtain ⟨c, -, i, u⟩ := A.entropy_bound_function a
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  exact ⟨c, (congrArg (· ∈ V) e).mp w.2, u.symm⟩
theorem pi_fixes_kappa (a : 𝓞 K) : W.π α (W.κ a) = W.κ a := let ⟨c, _, _, u⟩ := A.entropy_bound_function a; u ▸ AlgEquiv.commutes _ c
theorem s_le_t_pow : W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
  rw [(A.gen j).1, closure_le]
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
theorem kappa_in_S_j (a : 𝓞 K) : W.κ a ∈ W.S j := (A.s_le_t_pow.1 le_rfl).1.1 a
theorem f_in_S_j (l : Fin (C.r 3)) : W.f (W.i j) l ∈ W.S j := (A.s_le_t_pow.1 le_rfl).1.2 l
theorem h_in_S_j (j' : Fin W.n) : W.h (W.i j) j' 1 ∈ W.S j := eval2_mv_poly_in_S A.kappa_in_S_j A.f_in_S_j _
theorem h_i_j_one_in_Z (V : ValuationSubring ℂ) : W.h i j 1 ∈ W.Z V.toSubring i := eval2_mv_poly_in_S (fun a => le_sup_left (a := ring_hom_agreement_on_vanishing_elements _ _) (A.kappa_in_valuation_subring_image V a)) f_i_l_in_Z_O_i _
theorem Z_bounded_by_S_join_finite_range_eventually_constant : W.Z O (W.i j) ≤ W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F O := Z_O_i_le_S le_sup_right fun l => le_sup_left (a := W.S j) (A.f_in_S_j l)
theorem h_alpha_in (h : multiplier_structure D D d α) : W.h i j α ∈ W.OpSubgroupStructure (3 * d ^ 2) := eval2_mv_poly_in_S (fun a => base_ring_in_fixed_field (A.kappa_in_valuation_subring_image ⊤ a)) (A.zeta_ratio_in_scaled_set h i) _
theorem S_le_of_three_dvd_M (h : 3 ∣ M) : W.S j ≤ W.OpSubgroupStructure M := A.s_le_t_pow.2 ⟨⟨fun a => base_ring_in_fixed_field (A.kappa_in_valuation_subring_image ⊤ a), A.f_in_when_three_divides h _⟩, fixed_field_inv_closed (natCast_mem (W.OpSubgroupStructure M) N),
  fixed_field_inv_closed (fixed_field_antitone (M := 3 * 1 ^ 2) h (A.h_alpha_in positive_d))⟩
theorem pi_fixes_S_j_elements (m : γ ∈ D.tag_of 3) (u : a ∈ W.S j) : W.π (map_int_to_rat γ.1) a = a := invariant_characterization.1 (A.S_le_of_three_dvd_M dvd_rfl u) γ m
theorem U_j_factorization (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l, l = W.i j ∨ l ∈ T → ∃ P, W.U j = X l * P := by
  obtain ⟨T, m, u⟩ := (A.gen j).2.2.2
  exact ⟨T, m, fun l h => h.elim (fun e => e ▸ (dvd_mul_right _ _).trans u) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans u⟩
theorem zeta_one_nonzero (j : Fin W.n) : W.ζ 1 (W.i j) ≠ 0 := fun e => by
  obtain ⟨_, -, u⟩ := A.U_j_factorization j
  obtain ⟨P, u⟩ := u _ (.inl rfl)
  exact (A.gen j).2.1 (by simp [h, u, e])
theorem eval2_U_j_scaling (j : Fin W.n) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] (κ : 𝓞 K →+* R) (c : R) x,
    eval₂ κ (fun l => c * x l) (W.U j) = c ^ e * eval₂ κ x (W.U j) := by
  obtain ⟨e, u⟩ := (A.gen j).2.2.1
  refine ⟨e, fun R _ κ c x => ?_⟩
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = e by simp [← u (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum_fintype]]
  ring
theorem zeta_alpha_nonzero (h : multiplier_structure D D d α) (n : W.ζ 1 i ≠ 0) : W.ζ α i ≠ 0 := fun e => by
  have := A.pi_of_f_equals_zeta_ratio h i i
  simp [f, e, n] at this
theorem h_alpha_formula (h : multiplier_structure D D d α) (i : Fin (C.r 3)) (j' : Fin W.n) :
    ∃ e : ℕ, W.h i j' α = (W.ζ α (W.i j') / W.ζ 1 i) ^ e * W.π α (W.h (W.i j') j' 1) := by
  obtain ⟨e, u⟩ := A.eval2_U_j_scaling j'
  have n := A.zeta_alpha_nonzero h (A.zeta_one_nonzero j')
  refine ⟨e, Eq.trans ?_ (congrArg _ (eval₂_comp_left (W.π α : W.F →+* W.F) _ _ _).symm)⟩
  rw [← u, show (W.π α : W.F →+* W.F).comp W.κ = W.κ from RingHom.ext A.pi_fixes_kappa]
  exact congrArg (eval₂ _ · _) (funext fun l => ((congrArg _ (A.pi_of_f_equals_zeta_ratio h _ l)).trans (by field_simp)).symm)
theorem h_alpha_nonzero (h : multiplier_structure D D d α) (n : W.ζ 1 i ≠ 0) : W.h i j' α ≠ 0 := by
  obtain ⟨e, u⟩ := A.h_alpha_formula h i j'
  exact u ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.zeta_alpha_nonzero h (A.zeta_one_nonzero j')) n)) ((map_ne_zero _).2 (A.gen j').2.1)
theorem pS_alpha_le_S (h : multiplier_structure D D d α) (n : W.ζ 1 i ≠ 0) (k : ∀ a, W.κ a ∈ S) (k' : (N : W.F)⁻¹ ∈ S) (w : ∀ l, W.ζ α l / W.ζ 1 i ∈ S)
    (u : (W.h i j' α)⁻¹ ∈ S) : W.pS α (W.S j') ≤ S := by
  obtain ⟨e, he⟩ := A.h_alpha_formula h i j'
  obtain ⟨_, -, q⟩ := A.U_j_factorization j'
  obtain ⟨P, q⟩ := q _ (.inl rfl)
  have n1 := A.zeta_alpha_nonzero h (A.zeta_one_nonzero j')
  have shift_two := A.h_alpha_nonzero (j' := j') h n
  have degree_triple : W.π α (W.h (W.i j') j' 1) ≠ 0 := (map_ne_zero _).2 (A.gen j').2.1
  have q' : W.h i j' α = W.ζ α (W.i j') / W.ζ 1 i * eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) P := by simp [arithmetic_data_bundle_integral_extension_automorphism.h, q]
  refine map_le_iff_le_comap.2 (A.s_le_t_pow.2 ⟨⟨fun a => (congrArg (· ∈ S) (A.pi_fixes_kappa a)).mpr (k a), fun l => ?_⟩, by simpa using k', ?_⟩)
  · refine (congrArg (· ∈ S) ((A.pi_of_f_equals_zeta_ratio h _ l).trans ?_)).mpr (mul_mem (mul_mem (w l) (eval2_mv_poly_in_S k w P)) u)
    have square_cubic_bound := right_ne_zero_of_mul (q' ▸ shift_two)
    rw [q']; field_simp
  · refine (congrArg (· ∈ S) ((map_inv₀ (W.π α) _).trans ?_)).mpr (mul_mem (pow_mem (w (W.i j')) e) u)
    rw [he]; field_simp
theorem pS_one_equals_S : W.pS 1 S = S := Subring.ext fun _ => ⟨fun ⟨b, u, e⟩ => e ▸ (A.pi_one_eq_id b).symm ▸ u, fun u => ⟨_, u, A.pi_one_eq_id _⟩⟩
theorem S_join_S_j_prime_via_vanishing_invariant (l : W.S j ≤ S) (j' : Fin W.n) : S ⊔ W.S j' = alpha_mul_w_zero S _ (l (A.h_in_S_j j')) := by
  refine le_antisymm (sup_le (subring_le_integral_closure_integral_extension_automorphism _) (A.pS_one_equals_S.ge.trans (A.pS_alpha_le_S positive_d (A.zeta_one_nonzero j) (fun a => subring_le_integral_closure_integral_extension_automorphism _ (l (A.kappa_in_S_j a)))
    (subring_le_integral_closure_integral_extension_automorphism _ (l (A.s_le_t_pow.1 le_rfl).2.1)) (fun a => subring_le_integral_closure_integral_extension_automorphism _ (l (A.f_in_S_j a))) (inverse_in_integral_closure _)))) (localization_le_of_inverse_in _ (A.h_alpha_nonzero positive_d (A.zeta_one_nonzero j)) le_sup_left ?_)
  obtain ⟨e, he⟩ := A.h_alpha_formula positive_d (W.i j) j'
  rw [he, A.pi_one_eq_id, mul_inv, ← inv_pow, inv_div]
  exact le_sup_right (a := S) (mul_mem (pow_mem (A.f_in_S_j _) _) (A.s_le_t_pow.1 le_rfl).2.2)
theorem S_join_F_valuation_subring_via_vanishing_invariant (V : ValuationSubring ℂ) (n : V.valuation N = 1) : W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F V.toSubring = alpha_mul_w_zero _ _ (A.h_i_j_one_in_Z (i := W.i j) (j := j) V) := by
  refine le_antisymm (sup_le (A.s_le_t_pow.2 ⟨⟨fun a => subring_le_integral_closure_integral_extension_automorphism _ (le_sup_left (a := ring_hom_agreement_on_vanishing_elements _ _) (A.kappa_in_valuation_subring_image V a)), fun l => subring_le_integral_closure_integral_extension_automorphism _ (f_i_l_in_Z_O_i l)⟩,
    subring_le_integral_closure_integral_extension_automorphism _ (le_sup_left (a := ring_hom_agreement_on_vanishing_elements _ _) ⟨(N : algebraic_closure_Q_in_C)⁻¹, ?_, by simp⟩), inverse_in_integral_closure _⟩) (le_sup_left.trans (subring_le_integral_closure_integral_extension_automorphism _)))
    (localization_le_of_inverse_in _ (A.gen j).2.1 A.Z_bounded_by_S_join_finite_range_eventually_constant (le_sup_left (a := W.S j) (A.s_le_t_pow.1 le_rfl).2.2))
  exact (V.valuation_le_one_iff _).1 (by simp [n])
theorem theta_nonzero_divisibility_equivariance (m : y ∈ D.X) (l : W.S j ≤ W.L y) : C.θ 3 y (W.i j) ≠ 0 := fun e => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  refine (((A.val 1 1 positive_d i (W.i j)).2 y m).2 n).2.spectrum_ncard (div_ne_zero (A.zeta_one_nonzero j) ((A.reg y m i).1 n).1) ?_ (by simp [e])
  rw [f, inv_div]
  exact l (A.f_in_S_j i)
theorem theta_ratio_membership (m : y ∈ D.X) (n : C.θ 3 y i ≠ 0) (l : Fin (C.r 3)) : W.set_indicator_representation y (W.f i l) (C.θ 3 y l / C.θ 3 y i) :=
  (((A.val 1 1 positive_d i l).2 y m).2 n).2
theorem sup_level_bound (m : y ∈ D.X) (l : W.S j ≤ W.L y) : W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) ≤ W.L y :=
  (integral_closure_le_adjoin_valuation_subring_equivalence (subset_integral_closure (A.h_i_j_one_in_Z ⊤)) ((A.S_join_F_valuation_subring_via_vanishing_invariant ⊤ (by
    simpa using ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1 (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))))).le.trans fun _ ⟨n, u⟩ => ⟨n, subset_integral_closure u⟩)).trans
    (localization_le_of_inverse_in _ (A.gen j).2.1 ((A.reg y m _).1 (A.theta_nonzero_divisibility_equivariance m l)).2 (l (A.s_le_t_pow.1 le_rfl).2.2))
theorem prod_pow_units {p : ℕ} {v : transcendental_witness p} {ε : W.S j →+* v.V} (h : W.triplet_structure y (orbit_embedding v ε)) : matrix_inverse_data v C (W.i j) y := by
  have n := A.theta_nonzero_divisibility_equivariance h.lift_zero_mem h.le
  have e : ∀ l, C.θ 3 y l / C.θ 3 y (W.i j) = ε ⟨_, A.f_in_S_j l⟩ := fun l => (A.theta_ratio_membership h.lift_zero_mem n l).is_lift_unique (h ⟨_, A.f_in_S_j l⟩)
  obtain ⟨T, m, q⟩ := A.U_j_factorization j
  refine ⟨h.lift_zero_mem, n, fun l => e l ▸ (ε _).2, T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  rw [e, ← v.V.valuation_eq_one_iff]
  refine (IsUnit.of_mul_eq_one (⟨_, eval2_mv_poly_in_S A.kappa_in_S_j A.f_in_S_j P⟩ * ⟨_, (A.s_le_t_pow.1 le_rfl).2.2⟩) (Subtype.ext ?_)).map ε
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [arithmetic_data_bundle_integral_extension_automorphism.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
end main_axioms_valuation_subring_equivalence
end arithmetic_data_bundle_integral_extension_automorphism

end almost_complex_lattice_automorphic.integral_extension_automorphism
