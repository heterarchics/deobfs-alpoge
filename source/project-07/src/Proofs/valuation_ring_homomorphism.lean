module
public import Proofs.valuation_lifting_specialization
public import Proofs.resultant_degree_bounds_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler bounded_height_framework.V

namespace valuation_derivation_defect

section Val
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

theorem val_eq_phi_on_subring {g : K} (h : g ∈ z.A) : z.val g = z.φ ⟨g, h⟩ := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, h, ↓reduceDIte]

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_eq_phi_on_subring z (zero_mem _)]
  exact map_zero z.φ

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_eq_phi_on_subring z (one_mem _)]
  exact map_one z.φ

theorem valuation_preserves_natural_cast (n : ℕ) : z.val (n : K) = n := by
  rw [val_eq_phi_on_subring z (natCast_mem _ n)]
  exact map_natCast z.φ n

theorem add_preserves_val {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_phi_on_subring z (add_mem ha hb), val_eq_phi_on_subring z ha, val_eq_phi_on_subring z hb]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_phi_on_subring z (mul_mem ha hb), val_eq_phi_on_subring z ha, val_eq_phi_on_subring z hb]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem val_preserves_nat_pow {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [val_eq_phi_on_subring z (pow_mem ha n), val_eq_phi_on_subring z ha]
  exact map_pow z.φ ⟨a, ha⟩ n

theorem val_ne_zero_2 {g : K} (hg : g ∈ z.A) (hi : g⁻¹ ∈ z.A) (h0 : g ≠ 0) : z.val g ≠ 0 := by
  intro h
  have := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hg hi
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h, zero_mul] at this
  exact one_ne_zero this

theorem holds_for_eval_mem {S : Subsemiring K} {x : K} (hx : x ∈ S) (p : K[X]) (hp : ∀ i, p.coeff i ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx i)

end Val

section sup_norm_equivalence
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] (D : Derivation k K K)
  (D' : Derivation ℤ F F) (z : valuation_data_diophantine_approximation_framework_2 K F) (s : F)

def derivation_defect (g : K) : F := D' (z.val g) - z.val (D g) * s

def derivation_domain : Subsemiring K where
  carrier := {g | g ∈ z.A ∧ D g ∈ z.A}
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  one_mem' := ⟨one_mem _, by rw [Derivation.map_one_eq_zero]; exact zero_mem _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩

variable {D D' z s}

theorem derivation_defect_zero : derivation_defect D D' z s 0 = 0 := by
  simp only [derivation_defect, map_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, zero_mul, sub_zero]

theorem derivation_defect_one : derivation_defect D D' z s 1 = 0 := by
  simp only [derivation_defect, Derivation.map_one_eq_zero, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, zero_mul, sub_zero]

theorem derivation_defect_add {a b : K} (ha : a ∈ derivation_domain D z) (hb : b ∈ derivation_domain D z) :
    derivation_defect D D' z s (a + b) = derivation_defect D D' z s a + derivation_defect D D' z s b := by
  simp only [derivation_defect]
  rw [add_preserves_val z ha.1 hb.1, map_add, map_add, add_preserves_val z ha.2 hb.2]
  ring

theorem derivation_defect_mul {a b : K} (ha : a ∈ derivation_domain D z) (hb : b ∈ derivation_domain D z) :
    derivation_defect D D' z s (a * b) = z.val a * derivation_defect D D' z s b + z.val b * derivation_defect D D' z s a := by
  simp only [derivation_defect]
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha.1 hb.1]
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [add_preserves_val z (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2), valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha.1 hb.2, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hb.1 ha.2]
  ring

variable (D D' z s) in
def flat : Subsemiring K where
  carrier := {g | g ∈ derivation_domain D z ∧ derivation_defect D D' z s g = 0}
  zero_mem' := ⟨zero_mem _, derivation_defect_zero⟩
  one_mem' := ⟨one_mem _, derivation_defect_one⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [derivation_defect_add ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [derivation_defect_mul ha.1 hb.1, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩

theorem derivation_defect_pow_succ {y : K} (hy : y ∈ derivation_domain D z) (n : ℕ) :
    derivation_defect D D' z s (y ^ (n + 1)) = (n + 1) * z.val y ^ n * derivation_defect D D' z s y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivation_defect_mul (pow_mem hy _) hy, ih, val_preserves_nat_pow z hy.1]
    push_cast
    ring

theorem derivation_defect_eval_poly {y : K} (hy : y ∈ derivation_domain D z) (p : K[X]) (hp : ∀ i, p.coeff i ∈ flat D D' z s) :
    p.eval y ∈ derivation_domain D z ∧ (derivative p).eval y ∈ z.A ∧
      derivation_defect D D' z s (p.eval y) = z.val ((derivative p).eval y) * derivation_defect D D' z s y := by
  rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ (fun q : K[X] => q.eval y ∈ derivation_domain D z ∧ (derivative q).eval y ∈ z.A ∧
      derivation_defect D D' z s (q.eval y) = z.val ((derivative q).eval y) * derivation_defect D D' z s y) ?_ ?_ ?_
  · rintro q r ⟨hq, hq', h_fourth_component_2⟩ ⟨hr, hr', hrd⟩
    simp only [eval_add, derivative_add]
    refine ⟨add_mem hq hr, add_mem hq' hr', ?_⟩
    rw [derivation_defect_add hq hr, h_fourth_component_2, hrd, add_preserves_val z hq' hr', add_mul]
  · refine ⟨by rw [eval_zero]; exact zero_mem _, by rw [derivative_zero, eval_zero]; exact zero_mem _, ?_⟩
    rw [eval_zero, derivative_zero, eval_zero, derivation_defect_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, zero_mul]
  · intro i _
    have ha := hp i
    simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_C_mul_X_pow]
    refine ⟨mul_mem ha.1 (pow_mem hy i), mul_mem (mul_mem ha.1.1 (natCast_mem _ i)) (pow_mem hy.1 _), ?_⟩
    rw [derivation_defect_mul ha.1 (pow_mem hy i), ha.2, mul_zero, add_zero]
    cases i with
    | zero => simp [derivation_defect_one, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
    | succ m =>
      rw [derivation_defect_pow_succ hy m, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (mul_mem ha.1.1 (natCast_mem _ _)) (pow_mem hy.1 _),
        valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha.1.1 (natCast_mem _ _), valuation_preserves_natural_cast, val_preserves_nat_pow z hy.1, Nat.add_sub_cancel]
      push_cast
      ring

end sup_norm_equivalence

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ring_hom_from_pq (t y : K) : k[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y

theorem eval_bivariate_eq_map_eval (t y : K) (P : k[X][X]) : ring_hom_from_pq t y P = (P.map (aeval t).toRingHom).eval y := by
  rw [eval_map]
  rfl

theorem derivative_nonzero_under_good_root_condition [CharZero k] {G : k[X][X]} {t y : K} (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) :
    ring_hom_from_pq t y (derivative G) ≠ 0 := by
  have key : ∀ P : k[X][X], aeval y (P.map (aeval (AdjoinSimple.gen k t)).toRingHom) = ring_hom_from_pq t y P := by
    intro P
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => P.eval₂ f y) (RingHom.ext fun p => resultant_degree_bounds_2.algebraMap_aeval_gen_commutes t p)
  have h := (resultant_degree_bounds_2.separable_under_adjoin_map hM).aeval_derivative_ne_zero (x := y) (by rw [key]; exact hM.root)
  rwa [derivative_map, key] at h

def intermediate_field_of_rat_func (t y : K) : IntermediateField k K where
  carrier := {g | ∃ P Q : k[X][X], ring_hom_from_pq t y Q ≠ 0 ∧ g = ring_hom_from_pq t y P / ring_hom_from_pq t y Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' c := ⟨C (C c), 1, by simp, by simp [ring_hom_from_pq]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : ring_hom_from_pq t y P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩

theorem every_element_is_quotient_of_eval {G : k[X][X]} {t y : K} (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) (g : K) :
    ∃ P Q : k[X][X], ring_hom_from_pq t y Q ≠ 0 ∧ g = ring_hom_from_pq t y P / ring_hom_from_pq t y Q := by
  have hle : k⟮t, y⟯ ≤ intermediate_field_of_rat_func t y := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨C X, 1, by simp, by simp [ring_hom_from_pq]⟩
    · exact ⟨X, 1, by simp, by simp [ring_hom_from_pq]⟩
  have hg : g ∈ k⟮t, y⟯ := by
    rw [hM.adjoin_eq]
    trivial
  exact hle hg

open Classical in
def coeff_support_finset (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).coeffs

open Classical in
theorem coeff_mem_support_finset (P : k[X][X]) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    (P.coeff i).coeff j ∈ coeff_support_finset P := by
  refine Finset.mem_biUnion.mpr ⟨i, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

end Model

end valuation_derivation_defect

open valuation_derivation_defect in
theorem specialization_implies_main : valuation_derivation_defect := by
  intro hP k K _ _ _ _ G t y D hM Γ
  classical
  choose P Q hQ hPQ using every_element_is_quotient_of_eval hM
  obtain ⟨Γ', h_step_infimum⟩ : ∃ Γ' : Finset K, Γ' = ({t, y, D y, (ring_hom_from_pq t y (derivative G))⁻¹} : Finset K) ∪ Γ ∪
      Γ.image (fun g => (ring_hom_from_pq t y (Q g))⁻¹) ∪ Γ.image (fun g => D (ring_hom_from_pq t y (Q g))⁻¹) := ⟨_, rfl⟩
  obtain ⟨h_integral_valuation_lift, h_continuous_map⟩ : ∃ h_integral_valuation_lift : Finset k, h_integral_valuation_lift = coeff_support_finset G ∪ Γ.biUnion (fun g => coeff_support_finset (P g) ∪ coeff_support_finset (Q g)) :=
    ⟨_, rfl⟩
  obtain ⟨Γ₀, B, hsub, hB, hBc, reduce_polynomial_identity_to_S⟩ := hP k K G t y hM Γ' h_integral_valuation_lift
  refine ⟨Γ₀, B, hB, hBc, fun F _ z₀ hz₀ t' y' hG hBt => ?_⟩
  obtain ⟨z, hz, over_field, ht, hy⟩ := reduce_polynomial_identity_to_S F z₀ hz₀ t' y' hG hBt
  have hA : ∀ x ∈ Γ', x ∈ z.A := hz.1
  have first_map_eq : ∀ x ∈ ({t, y, D y, (ring_hom_from_pq t y (derivative G))⁻¹} : Finset K), x ∈ z.A := fun x hx =>
    hA x (by rw [h_step_infimum]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have h_card_le_a : ∀ g ∈ Γ, g ∈ z.A := fun g hg =>
    hA g (by rw [h_step_infimum]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg)))
  refine ⟨z, ⟨h_card_le_a, hz.2⟩, over_field, ht, hy, fun D' h_diff_det_2 hD' g hg => ?_⟩
  have hconst : ∀ c ∈ h_integral_valuation_lift, algebraMap k K c ∈ flat D D' z (D' t') := by
    intro c hc
    obtain ⟨hermitian_matrix_eq, h_s_c_ne_zero⟩ := over_field c (hz₀.1 c (hsub hc))
    refine ⟨⟨hermitian_matrix_eq, by rw [Derivation.map_algebraMap]; exact zero_mem _⟩, ?_⟩
    simp only [derivation_defect, Derivation.map_algebraMap, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, zero_mul, sub_zero, h_s_c_ne_zero, hD']
  have hcoeff : ∀ R : k[X][X], coeff_support_finset R ⊆ h_integral_valuation_lift → ∀ i j,
      algebraMap k K ((R.coeff i).coeff j) ∈ flat D D' z (D' t') := by
    intro R hR i j
    by_cases h0 : (R.coeff i).coeff j = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · exact hconst _ (hR (coeff_mem_support_finset R i j h0))
  have htf : t ∈ flat D D' z (D' t') := by
    refine ⟨⟨first_map_eq t (by simp), by rw [h_diff_det_2]; exact one_mem _⟩, ?_⟩
    simp only [derivation_defect, h_diff_det_2, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, one_mul, ht, sub_self]
  have hcf : ∀ R : k[X][X], coeff_support_finset R ⊆ h_integral_valuation_lift → ∀ i, aeval t (R.coeff i) ∈ flat D D' z (D' t') := by
    intro R hR i
    rw [aeval_def, ← eval_map]
    exact holds_for_eval_mem htf _ fun j => by rw [coeff_map]; exact hcoeff R hR i j
  have h_continuous_on_2 : coeff_support_finset G ⊆ h_integral_valuation_lift := by
    rw [h_continuous_map]
    exact Finset.subset_union_left
  have hyw : y ∈ derivation_domain D z := ⟨first_map_eq y (by simp), first_map_eq (D y) (by simp)⟩
  obtain ⟨-, h_log_height_bound_6, h_ih_result_3⟩ := derivation_defect_eval_poly hyw (G.map (aeval t).toRingHom)
    (fun i => by rw [coeff_map]; exact hcf G h_continuous_on_2 i)
  rw [derivative_map, ← eval_bivariate_eq_map_eval] at h_log_height_bound_6 h_ih_result_3
  rw [← eval_bivariate_eq_map_eval, show ring_hom_from_pq t y G = 0 from hM.root, derivation_defect_zero] at h_ih_result_3
  have kernel_nonzero := val_ne_zero_2 z h_log_height_bound_6 (first_map_eq _ (by simp)) (derivative_nonzero_under_good_root_condition hM)
  have hyf : y ∈ flat D D' z (D' t') := ⟨hyw, (mul_eq_zero.mp h_ih_result_3.symm).resolve_left kernel_nonzero⟩
  have complex_sign_to_zmod2 : ∀ R : k[X][X], coeff_support_finset R ⊆ h_integral_valuation_lift → ring_hom_from_pq t y R ∈ flat D D' z (D' t') := by
    intro R hR
    rw [eval_bivariate_eq_map_eval]
    exact holds_for_eval_mem hyf _ fun i => by rw [coeff_map]; exact hcf R hR i
  have hPc : coeff_support_finset (P g) ⊆ h_integral_valuation_lift := fun c hc => by
    rw [h_continuous_map]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_left _ hc⟩)
  have one_minus_eps_commutes_with_ad : coeff_support_finset (Q g) ⊆ h_integral_valuation_lift := fun c hc => by
    rw [h_continuous_map]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_right _ hc⟩)
  have hQf := complex_sign_to_zmod2 _ one_minus_eps_commutes_with_ad
  have hinv : (ring_hom_from_pq t y (Q g))⁻¹ ∈ derivation_domain D z := by
    refine ⟨hA _ ?_, hA _ ?_⟩ <;> rw [h_step_infimum]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  have inv_differentiable := derivation_defect_mul (D' := D') (s := D' t') hQf.1 hinv
  rw [mul_inv_cancel₀ (hQ g), derivation_defect_one, hQf.2, mul_zero, add_zero] at inv_differentiable
  have h_rho_fixed : (ring_hom_from_pq t y (Q g))⁻¹ ∈ flat D D' z (D' t') :=
    ⟨hinv, (mul_eq_zero.mp inv_differentiable.symm).resolve_left (val_ne_zero_2 z hQf.1.1 hinv.1 (hQ g))⟩
  have hgf : g ∈ flat D D' z (D' t') := by
    rw [hPQ g, div_eq_mul_inv]
    exact mul_mem (complex_sign_to_zmod2 _ hPc) h_rho_fixed
  exact sub_eq_zero.mp hgf.2

end bounded_height_framework.valuation_transcendence_main
