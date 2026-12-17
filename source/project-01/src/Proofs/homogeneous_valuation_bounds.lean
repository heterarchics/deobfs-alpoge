import Proofs.bounded_roots_genus_two
import Proofs.poly_composition_height
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 MvPolynomial height_comparison_framework
noncomputable section
section
variable {k Φ ι κ : Type} [Field k] [Field Φ] [Algebra k Φ] [Fintype ι] [Fintype κ] {v O : surjective_valuation_structure k Φ} {x : Φ}
  {y : ι → Φ} {p : ι → k}
omit [Fintype ι] in
theorem val_scaled_by_unit {h : Φ} (c : v.special_inverse_set (h • y) p) : v.special_inverse_set y p :=
  ⟨c.1, c.2.elim fun a e => ⟨a * h, fun i => by rw [mul_assoc]; exact e i⟩⟩
omit [Fintype κ] in
theorem valuation_aeval_homogeneous_valuation_homogeneous_polynomials_3 (c : v.special_inverse_set y p) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : v.special_inverse_set (fun i => aeval y (G i)) fun i => eval p (G i) :=
  ⟨fun e => c.1 (nd p (congrFun e)), c.2.elim fun s e => ⟨s ^ a, fun i => by
    rw [← aeval_smul_homogeneous_valuation_ring_hom_properties_8 (hG i)]; exact poly_congruent_mod_uniformizer_implies_divisibility zero_le_one e _⟩⟩
theorem specialized_aeval [Infinite k] {A : MvPolynomial (Fin 2) k} {m : ℕ} (hA : A.IsHomogeneous m) (hx : Transcendental k x)
    (h : aeval ![x, 1] A = 0) : A = 0 := by
  have ev : ∀ {L : Type} [CommRing L] [Algebra k L] (c : L),
      Polynomial.aeval c (aeval ![Polynomial.X, 1] A : Polynomial k) = aeval ![c, 1] A := fun c => by
    rw [comp_aeval_apply]
    exact congrArg (aeval · A) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := _root_.transcendental_iff.1 hx _ ((ev x).trans h)
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right (X_ne_zero 1)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, map_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))
theorem valuation_pair_from_relation {c : k} (h : set_indicator_representation v x c) : v.special_inverse_set ![x, 1] ![c, 1] :=
  ⟨fun e => one_ne_zero (congrFun e 1), 1, Fin.forall_fin_two.2 ⟨by simpa [set_indicator_representation] using h, by simp⟩⟩
theorem valuation_negative_element (h : O.to_fin_conversion x < 0) : O.special_inverse_set ![x, 1] ![1, 0] :=
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  ⟨fun e => one_ne_zero (congrFun e 0), x⁻¹, Fin.forall_fin_two.2
    ⟨by simp [x0], by simpa using (O.at_valuation x⁻¹).mono (m := 1) (by rw [O.valuation_inv_eq_neg]; omega)⟩⟩
omit [Fintype ι] in
theorem valuation_scalar_multiple (c : v.special_inverse_set y p) {a : k} (a0 : a ≠ 0) : v.special_inverse_set y (a • p) :=
  ⟨smul_ne_zero a0 c.1, c.2.elim fun u e => ⟨a • u, fun j => by
    convert (e j).smul a using 1
    rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩⟩
theorem is_minimal_regular_neg.neg_log_sup_val (h : is_minimal_regular_neg O x) : O.neg_log_sup_val ![x, 1] = O.to_fin_conversion x ∧ ∀ v, v ≠ O → v.neg_log_sup_val ![x, 1] = 0 :=
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  ⟨surjective_valuation_structure.val_exact_at_index (i := 0) (Fin.forall_fin_two.2 ⟨O.at_valuation x, O.one_val_nonneg.mono h.neg.le⟩) (by simp [O.le_valuation_iff_int x0]),
    fun v ratio_le_sum_cross => surjective_valuation_structure.val_exact_at_index (i := 1) (Fin.forall_fin_two.2 ⟨h.reg v ratio_le_sum_cross, v.one_val_nonneg⟩) (by simp [surjective_valuation_structure.le_valuation_iff_general])⟩

variable [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ]
theorem value_group_invariant_under_reindexing (hy : y ≠ 0) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) (v : surjective_valuation_structure k Φ) :
    (fun i => aeval y (G i)) ≠ 0 ∧ v.neg_log_sup_val (fun i => aeval y (G i)) = a * v.neg_log_sup_val y := by
  obtain ⟨t, ht⟩ := v.kernel_nonempty hy
  obtain ⟨i, hi⟩ := not_forall.1 (mt (nd t) ht.1)
  rw [← ht.valuation_pull_scaled (hG i), surjective_valuation_structure.valuation_pull_scaled (hG i)] at hi
  exact ⟨fun e => hi ((congrFun e i).symm ▸ v.zero_all _), surjective_valuation_structure.val_exact_at_index (i := i)
    (fun j => by simpa using (surjective_valuation_structure.valuation_pull_scaled (hG j)).1 (v.valuation_ge_zero_of_zero_poly y _)) hi⟩
theorem is_minimal_regular_neg.var_selector (h : is_minimal_regular_neg O x) {t : Fin 2 → k} (ht : t ≠ 0) : ∃ v : surjective_valuation_structure k Φ, v.special_inverse_set ![x, 1] t := by
  by_cases e : t 1 = 0
  · refine ⟨O, ?_⟩
    convert valuation_scalar_multiple (valuation_negative_element h.neg) (a := t 0) fun s => ht (_root_.funext (Fin.forall_fin_two.2 ⟨s, e⟩))
    exact _root_.funext (Fin.forall_fin_two.2 (by simp [e]))
  obtain ⟨a1, -, -⟩ := h.sub_2 (t 0 / t 1)
  obtain ⟨T, t1, t2⟩ := roots_bounded_by_polynomial_list (k := k) (x - algebraMap k Φ (t 0 / t 1))
  obtain ⟨v, ratio_le_sum_cross, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by have := a1.neg; rw [a1.reg.finsupp_degree_eq_sum_monomial_lemmas]; omega))
  refine ⟨v, ?_⟩
  convert valuation_scalar_multiple (valuation_pair_from_relation (v.le_valuation_iff_general.2 (.inr ((t1 v).1 ratio_le_sum_cross)))) e
  exact _root_.funext (Fin.forall_fin_two.2 (by simp [mul_div_cancel₀ _ e]))
theorem is_minimal_regular_neg.height_aeval_T (h : is_minimal_regular_neg O x) (h1 : O.to_fin_conversion x = -1) (N : ℕ) : ∀ b, is_regular_at_valuation_homogeneous_polynomials_3 O b → O.valuation_bound_by_exp b (-N) →
    ∃ A : MvPolynomial (Fin 2) k, A.IsHomogeneous N ∧ aeval ![x, 1] A = b := by
  induction N with
  | zero =>
    intro b r e
    obtain ⟨c, rfl⟩ := r.const ((regular_iff_valuation_bound O le_rfl).1 e)
    exact ⟨C c, isHomogeneous_C _ c, aeval_C _ c⟩
  | succ N ih =>
    intro b r e
    obtain ⟨c, hc⟩ := subgroup_map (pow_ne_zero (N + 1) fun e : x = 0 => by simp [e] at h1) (e.mono (by simp [h1]))
    obtain ⟨A, a1, a2⟩ := ih _ (fun v ratio_le_sum_cross => (r v ratio_le_sum_cross).sub_2 ((h.reg.pow _ v ratio_le_sum_cross).smul c)) (hc.mono (by simp [h1]))
    exact ⟨_, (a1.mul (isHomogeneous_X k 1)).add ((isHomogeneous_X_pow 0 _).C_mul c), by simp [a2, Algebra.smul_def]⟩
end

variable {K : Type} [Field K] [NumberField K] {P P' : valuation_ring_structure (alg_closure K) 2}
theorem reduction_map_lift_addMonoidHom {ι τ : Type} (A : ι → MvPolynomial τ (alg_closure K)) {j : ι} (h0 : A j ≠ 0)
    (h : ∀ σ : alg_closure K ≃ₐ[K] alg_closure K, ∃ c, ∀ i, map (σ : alg_closure K →+* alg_closure K) (A i) = C c * A i) :
    ∃ (s : alg_closure K) (B : ι → MvPolynomial τ K), s ≠ 0 ∧ ∀ i, map (algebraMap K (alg_closure K)) (B i) = C s * A i := by
  obtain ⟨α, a0⟩ := exists_coeff_ne_zero h0
  choose B hB using fun i => (mem_range_map_iff_coeffs_subset (f := algebraMap K (alg_closure K))
    (x := C ((A j).coeff α)⁻¹ * A i)).2 fun t ht => (InfiniteGalois.mem_range_algebraMap_iff_fixed t).2 fun σ => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 ht
      obtain ⟨c, hc⟩ := h σ
      have e : ∀ i β, σ ((A i).coeff β) = c * (A i).coeff β := fun i β => by
        rw [← coeff_C_mul, ← hc, coeff_map]; rfl
      have c0 : c ≠ 0 := left_ne_zero_of_mul (e j α ▸ (map_ne_zero σ).2 a0)
      rw [coeff_C_mul, map_mul, map_inv₀, e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ c0]
  exact ⟨_, B, inv_ne_zero a0, hB⟩
omit [NumberField K] in
theorem compatible_norm_map_structure.map {σ : alg_closure K ≃ₐ[K] alg_closure K} {τ : P.Φ →+* P.Φ} (t : compatible_norm_map_structure P σ τ) {ι : Type} {y : ι → P.Φ} (h : ∀ i, τ (y i) = y i)
    (A : MvPolynomial ι (alg_closure K)) : τ (MvPolynomial.aeval y A) = MvPolynomial.aeval y (map (σ : alg_closure K →+* alg_closure K) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, t.1]; rfl
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h]
theorem hensel_lemma_uniqueness (d : is_eigenform_under_fixing_subgroup P) : ∃ (s : alg_closure K) (q : embedding_data_multivariate_system_framework K 2), s ≠ 0 ∧ map (algebraMap K (alg_closure K)) q = C s * P.H := by
  obtain ⟨s, B, a, b⟩ := reduction_map_lift_addMonoidHom (fun _ : Unit => P.H) (j := ()) P.minimal_poly_irreducible.1 fun σ => by
    obtain ⟨τ, t⟩ := d σ
    have h1 := P.minimal_poly_irreducible.2.map (σ : alg_closure K →+* alg_closure K)
    obtain ⟨R, e⟩ := (P.aeval_pull_iff h1).1 (by
      rw [← t.map t.2, (P.aeval_pull_iff P.minimal_poly_irreducible.2).2 dvd_rfl, map_zero])
    rcases eq_or_ne R 0 with rfl | poly_f
    · exact ⟨0, fun _ => by rw [e, mul_zero, C_0, zero_mul]⟩
    have h2 := h1.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain P.minimal_poly_irreducible.1 poly_f, add_le_iff_nonpos_right, Nat.le_zero,
      totalDegree_eq_zero_iff_eq_C] at h2
    exact ⟨_, fun _ => by rw [e, mul_comm, ← h2]⟩
  exact ⟨s, _, a, b ()⟩

def good_data_structure_homogeneous_approximation_4 {ι : Type} (m : ℕ) (A : ι → embedding_data_multivariate_system_framework K 1) : Prop :=
  (∀ i, (A i).IsHomogeneous m) ∧ ∀ t, (∀ i, eval t (map (algebraMap K (alg_closure K)) (A i)) = 0) → t = 0
def ring_hom_commutes_with_aeval_auxiliary_constructions {ι : Type} (x : P.Φ) (A : ι → embedding_data_multivariate_system_framework K 1) (i : ι) : P.Φ := aeval ![x, 1] (map (algebraMap K (alg_closure K)) (A i))
variable {O : surjective_valuation_structure (alg_closure K) P.Φ} {x : P.Φ}

theorem exists_non_degenerate_family_proportional (d : is_eigenform_under_fixing_subgroup P) (hO : stabilizer_of_fixed_point P O) (h : FiniteDimAlgebraicClosure P O x) (h1 : O.to_fin_conversion x = -1) :
    ∃ (A : Fin 3 → embedding_data_multivariate_system_framework K 1) (u : P.Φ), good_data_structure_homogeneous_approximation_4 P.e A ∧ ring_hom_commutes_with_aeval_auxiliary_constructions x A = u • P.y := by
  classical
  have commutator_defect_with_ab := O.valuation_nonzero_implies_transcendental h.1.neg.ne
  obtain ⟨_, ⟨u, ⟨u0, u1⟩, rfl⟩, primrec_snd_unpair⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ u, (u ≠ 0 ∧ ∀ i, is_regular_at_valuation_homogeneous_polynomials_3 O (u * P.y i)) ∧ O.to_fin_conversion u = n)
    ⟨0, fun _ ⟨u, a, e⟩ => e ▸ by simpa [P.one] using (a.2 P.b).le⟩ (by
      choose p p0 p1 p2 _ using fun i => h.1.clear (P.y i)
      refine ⟨_, ∏ i, p i, ⟨Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i v ratio_le_sum_cross => ?_⟩, rfl⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      simpa using (surjective_valuation_structure.valuation_bound_by_exp.prod_2 (s := Finset.univ.erase i) (n := fun _ => 0) fun j _ => p1 j v ratio_le_sum_cross).mul (p2 i v ratio_le_sum_cross))
  have nat_index_eq : ∀ v, v ≠ O → v.neg_log_sup_val (u • P.y) = 0 := fun v ratio_le_sum_cross => by
    obtain ⟨i, hi⟩ : ∃ i, ¬ v.valuation_bound_by_exp (u * P.y i) 1 := by_contra fun n => by
      obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := separating_element_for_two_orders (fun s => s O x h.1.reg h1) ratio_le_sum_cross
      have z0 : z⁻¹ ≠ 0 := inv_ne_zero fun e => by simp [e] at total_scale
      have := primrec_snd_unpair _ ⟨z⁻¹ * u, ⟨mul_ne_zero z0 u0, fun i w hw => by
        rw [mul_assoc, surjective_valuation_structure.val_mul_shift z0, w.valuation_inv_eq_neg]
        by_cases e : w = v
        · rw [e, power_p_minus_one_in_closure]; exact by_contra fun s => n ⟨i, s⟩
        · rw [four_vector_interleave w e hw]; exact u1 i w hw⟩, rfl⟩
      rw [O.valuation_mul_valuation_padic_norm_relations z0 u0, O.valuation_inv_eq_neg] at this
      omega
    exact surjective_valuation_structure.val_exact_at_index (i := i) (fun j => u1 j v ratio_le_sum_cross) hi
  have pair_two_eq_add : O.neg_log_sup_val (u • P.y) = -P.e := by
    rw [P.frechet_deriv_expansion, ← ht_smul_eq_ht P.y u0, E291425.ht, finsum_eq_single _ O fun v ratio_le_sum_cross => by rw [nat_index_eq v ratio_le_sum_cross, neg_zero], neg_neg]
  choose A a1 a2 using fun i => h.1.height_aeval_T h1 P.e _ (u1 i) (pair_two_eq_add ▸ O.val_of_apply_le_val_of (u • P.y) i)
  obtain ⟨s, B, s0, b⟩ := reduction_map_lift_addMonoidHom A (j := P.b) (fun e => u0 (by simpa [e, P.one] using (a2 P.b).symm)) fun σ => by
    obtain ⟨τ, t⟩ := d σ
    obtain ⟨c, hc⟩ := is_regular_at_valuation_homogeneous_polynomials_3.const (O := O) (a := τ u / u) (fun v ratio_le_sum_cross => by
      obtain ⟨i, i0, choice_I2_lower_bound⟩ := v.exists_max_val_eq_eval (smul_ne_zero u0 P.generating_tuple_nonzero)
      have r := (hO.algebraic_elements_are_base t (u1 i) v ratio_le_sum_cross).mul (v.at_valuation (u * P.y i)⁻¹)
      rwa [v.valuation_inv_eq_neg, show v.to_fin_conversion (u * P.y i) = 0 from choice_I2_lower_bound.trans (nat_index_eq v ratio_le_sum_cross), map_mul, t.2, ← div_eq_mul_inv,
        mul_div_mul_right _ _ (right_ne_zero_of_mul i0)] at r)
      (by rw [O.valuation_div_eq_sub ((map_ne_zero τ).2 u0) u0, hO σ τ t, sub_self])
    refine ⟨c, fun i => sub_eq_zero.1 (specialized_aeval (((a1 i).map _).sub ((a1 i).C_mul c)) commutator_defect_with_ab ?_)⟩
    rw [map_sub, ← t.map (Fin.forall_fin_two.2 ⟨h.2 σ τ t, map_one τ⟩), map_mul, aeval_C, a2, ← hc, map_mul, t.2,
      ← mul_assoc, div_mul_cancel₀ _ u0, sub_self]
  refine ⟨B, algebraMap _ _ s * u, ⟨fun i => IsHomogeneous.of_map (algebraMap K (alg_closure K)).injective
    (b i ▸ (a1 i).C_mul s), fun t ht => by_contra fun n => ?_⟩,
    _root_.funext fun i => by rw [ring_hom_commutes_with_aeval_auxiliary_constructions, b, map_mul, aeval_C, a2, ← mul_assoc]; rfl⟩
  obtain ⟨v, ratio_le_sum_cross⟩ := h.1.var_selector n
  obtain ⟨i, i0, choice_I2_lower_bound⟩ := v.exists_max_val_eq_eval (smul_ne_zero u0 P.generating_tuple_nonzero)
  have r := (ratio_le_sum_cross.valuation_pull_scaled (a1 i)).2 (by simpa [b, s0] using ht i)
  rw [surjective_valuation_structure.valuation_pull_scaled (a1 i), a2] at r
  replace r := ((v.le_valuation_iff_int i0).1 r).trans_eq choice_I2_lower_bound
  by_cases e : v = O
  · rw [e, pair_two_eq_add, h.1.neg_log_sup_val.1, h1] at r; omega
  · rw [nat_index_eq v e, h.1.neg_log_sup_val.2 v e] at r; omega

theorem non_degenerate_family_unique_up_to_scalar (h : is_minimal_regular_neg O x) {A B : Fin 3 → embedding_data_multivariate_system_framework K 1} {a b : ℕ} (hA : good_data_structure_homogeneous_approximation_4 a A) (hB : good_data_structure_homogeneous_approximation_4 b B) {α β : P.Φ}
    {u : Fin 3 → P.Φ} (e : ring_hom_commutes_with_aeval_auxiliary_constructions x A = α • u) (e' : ring_hom_commutes_with_aeval_auxiliary_constructions x B = β • u) : a = b ∧ ∃ c : K, ∀ i, A i = C c * B i := by
  have n1 : (![x, 1] : Fin 2 → P.Φ) ≠ 0 := fun s => one_ne_zero (congrFun s 1)
  have nat_index_eq : ∀ v : surjective_valuation_structure (alg_closure K) P.Φ, ring_hom_commutes_with_aeval_auxiliary_constructions x A ≠ 0 ∧ v.neg_log_sup_val (ring_hom_commutes_with_aeval_auxiliary_constructions x A) = _ := value_group_invariant_under_reindexing n1 (fun i => (hA.1 i).map _) hA.2
  have pair_two_eq_add : ∀ v : surjective_valuation_structure (alg_closure K) P.Φ, ring_hom_commutes_with_aeval_auxiliary_constructions x B ≠ 0 ∧ v.neg_log_sup_val (ring_hom_commutes_with_aeval_auxiliary_constructions x B) = _ := value_group_invariant_under_reindexing n1 (fun i => (hB.1 i).map _) hB.2
  obtain ⟨a0, u0⟩ := smul_ne_zero_iff.1 (e ▸ (nat_index_eq O).1)
  obtain ⟨index_three, -⟩ := smul_ne_zero_iff.1 (e' ▸ (pair_two_eq_add O).1)
  have pair_three_eq_mul := fun v : surjective_valuation_structure (alg_closure K) P.Φ => (v.eval_smul_eq_val_add_eval u0 a0).symm.trans (e ▸ (nat_index_eq v).2)
  have pair_four_eq_neg := fun v : surjective_valuation_structure (alg_closure K) P.Φ => (v.eval_smul_eq_val_add_eval u0 index_three).symm.trans (e' ▸ (pair_two_eq_add v).2)
  obtain ⟨c, c0, rfl⟩ := additive_function_constant O a0 index_three fun v ratio_le_sum_cross => by
    have := pair_three_eq_mul v
    have := pair_four_eq_neg v
    rw [h.neg_log_sup_val.2 v ratio_le_sum_cross] at *
    omega
  obtain rfl : a = b := by
    have s := pair_three_eq_mul O
    rw [O.valuation_mul_valuation_padic_norm_relations ((map_ne_zero _).2 c0) index_three, O.valuation_algebra_map_eq_zero, zero_add, pair_four_eq_neg, h.neg_log_sup_val.1] at s
    exact_mod_cast (mul_right_cancel₀ h.neg.ne s).symm
  have pair_five_eq_inv : ∀ i, map (algebraMap K (alg_closure K)) (A i) = C c * map (algebraMap K (alg_closure K)) (B i) := fun i =>
    sub_eq_zero.1 (specialized_aeval (((hA.1 i).map _).sub (((hB.1 i).map _).C_mul c)) (O.valuation_nonzero_implies_transcendental h.neg.ne) (by
      rw [map_sub, map_mul, aeval_C, sub_eq_zero]
      exact (congrFun e i).trans ((mul_assoc _ _ _).trans (congrArg _ (congrFun e' i).symm))))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (pair_two_eq_add O).1
  obtain ⟨γ, g_at_base⟩ := exists_coeff_ne_zero (show B j ≠ 0 from fun s => hj (by simp [ring_hom_commutes_with_aeval_auxiliary_constructions, s]))
  refine ⟨rfl, (A j).coeff γ / (B j).coeff γ, fun i => map_injective _ (algebraMap K (alg_closure K)).injective ?_⟩
  rw [pair_five_eq_inv, map_mul, map_C, map_div₀, ← coeff_map _ (A j), pair_five_eq_inv, coeff_C_mul, coeff_map,
    mul_div_cancel_right₀ _ ((map_ne_zero _).2 g_at_base)]

omit [NumberField K] in
theorem homogeneous_injective_system.Q_to_B {m : ℕ} (ψ : homogeneous_injective_system K 1 m) : good_data_structure_homogeneous_approximation_4 m ψ.F := ⟨ψ.hom, fun t h => ψ.lie_module_property t fun i => by
  rw [aeval_def, ← eval_map]; exact h i⟩
omit [NumberField K] in
theorem aeval_bind_commute_valuation_homogeneous_polynomials_3 {L ι τ : Type} [CommRing L] [Algebra (alg_closure K) L] (y : τ → L) (F : ι → MvPolynomial τ K) (G : MvPolynomial ι K) :
    aeval y (map (algebraMap K (alg_closure K)) (bind₁ F G)) =
      aeval (fun i => aeval y (map (algebraMap K (alg_closure K)) (F i))) (map (algebraMap K (alg_closure K)) G) := by
  rw [map_bind₁, aeval_bind₁]

theorem degree_relation_under_morphism {δ m : ℕ} (f : rigid_polynomial_system K δ) (δ0 : 0 < δ) (o : Over (d_minus f δ0) P P') (h : is_minimal_regular_neg O x) {z : P'.Φ}
    (ψ : homogeneous_injective_system K 1 m) (hψ : ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F 0 = ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F 1 * o.φ z) {A A' : Fin 3 → embedding_data_multivariate_system_framework K 1} {u : P.Φ} {u' : P'.Φ}
    (n : good_data_structure_homogeneous_approximation_4 P.e A) (e : ring_hom_commutes_with_aeval_auxiliary_constructions x A = u • P.y) (n' : good_data_structure_homogeneous_approximation_4 P'.e A') (e' : ring_hom_commutes_with_aeval_auxiliary_constructions z A' = u' • P'.y) :
    m * P'.e = δ * P.e ∧ ∃ c : K, ∀ i, bind₁ ψ.F (A' i) = C c * bind₁ A (f.F i) := by
  rw [mul_comm δ]
  refine non_degenerate_family_unique_up_to_scalar h ⟨fun i => (n'.1 i).aeval _ ψ.hom, fun t s => (homogeneous_injective_system.Q_to_B ψ).2 t (congrFun (n'.2 _ fun i =>
      (aeval_bind_commute_valuation_homogeneous_polynomials_3 t _ _).symm.trans (s i)))⟩ ⟨fun i => (f.hom i).aeval _ n.1, fun t s => n.2 t (congrFun
      ((d_minus f δ0).factorial_from_nonvanishing _ fun i => (aeval_bind_commute_valuation_homogeneous_polynomials_3 t _ _).symm.trans (s i)))⟩ (α := ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F 1 ^ P'.e * (o.φ u' * o.c))
    (β := u ^ δ) (u := (d_minus f δ0).primrec_fst_of_tuple P.y) (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · have k : ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F = ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F 1 • fun i => o.φ (![z, 1] i) :=
      _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)
    refine (aeval_bind_commute_valuation_homogeneous_polynomials_3 _ _ _).trans ((congrArg (aeval · _) k).trans ?_)
    rw [aeval_smul_homogeneous_valuation_ring_hom_properties_8 ((n'.1 i).map _), ← algHom_commutes_aeval_derivation_conductor_valuation, show aeval _ _ = u' * P'.y i from congrFun e' i, map_mul, o.eq,
      Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]
  · exact (aeval_bind_commute_valuation_homogeneous_polynomials_3 _ _ _).trans ((congrArg (aeval · _) e).trans (aeval_smul_homogeneous_valuation_ring_hom_properties_8 ((f.hom i).map _) _ _))

def from_2 (x : P.Φ) (S : Set (surjective_valuation_structure (alg_closure K) P.Φ)) : Set (finsupp_zmod_p K 1) :=
  option_to_vector '' {a | ∃ v ∈ S, v.special_inverse_set ![x, 1] (up (option_to_vector a))}
omit [NumberField K] in
theorem scalar_proportionality_descends {ι : Type} {t t' : ι → K} {c : alg_closure K} (h : up t' = c • up t) : ∃ a : K, t' = a • t := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, _root_.funext fun i => (algebraMap K (alg_closure K)).injective (by simpa [up] using congrFun h i)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun j => (algebraMap K (alg_closure K)).injective ?_⟩
  have a : algebraMap K (alg_closure K) (t' i) = c * algebraMap K _ (t i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact congrFun h j
omit [NumberField K] in
theorem evaluation_image_finite_and_nonzero {S : Set (surjective_valuation_structure (alg_closure K) P.Φ)} (h : S.Finite) : (from_2 x S).Finite ∧ 0 ∉ from_2 x S := by
  refine ⟨((h.biUnion fun v _ => Set.Subsingleton.finite (s := {a | v.special_inverse_set ![x, 1] (up (option_to_vector a))})
    fun a s b s' => ?_).subset fun a z => ?_).image _, ?_⟩
  · obtain ⟨c, e⟩ := (s.unique_2 s').elim fun _ => scalar_proportionality_descends
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    clear e s s'
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (e1.trans (mul_zero c)) one_ne_zero
    · obtain rfl : 0 = c := e1.trans (mul_one c)
      exact absurd (e0.trans (zero_mul a)) one_ne_zero
    · obtain rfl : 1 = c := e1.trans (mul_one c)
      exact congrArg some (e0.trans (one_mul a)).symm
  · exact z.elim fun v s => Set.mem_iUnion₂.2 ⟨v, s.1, s.2⟩
  · rintro ⟨a, ⟨v, -, s⟩, e⟩
    exact s.1 (by rw [e]; exact _root_.funext fun _ => map_zero _)
theorem FiniteDimAlgebraicClosure.center_submodule (h : FiniteDimAlgebraicClosure P O x) (d : is_eigenform_under_fixing_subgroup P) {v : surjective_valuation_structure (alg_closure K) P.Φ} (ratio_le_sum_cross : stabilizer_of_fixed_point P v) :
    ∃ a, v.special_inverse_set ![x, 1] (up (option_to_vector a)) := by
  by_cases e : v = O
  · exact ⟨none, by
      convert e ▸ valuation_negative_element h.1.neg
      exact _root_.funext (Fin.forall_fin_two.2 ⟨map_one _, map_zero _⟩)⟩
  obtain ⟨c, hc⟩ := v.lattice_shift_surjection (h.1.reg v e)
  obtain ⟨a, rfl⟩ := h.val d ratio_le_sum_cross hc
  exact ⟨some a, by
    convert valuation_pair_from_relation hc
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)⟩
omit [NumberField K] in
theorem good_data_structure_homogeneous_approximation_4.center_submodule {ι : Type} {m : ℕ} {A : ι → embedding_data_multivariate_system_framework K 1} (n : good_data_structure_homogeneous_approximation_4 m A) {v : surjective_valuation_structure (alg_closure K) P.Φ} {t : finsupp_zmod_p K 1}
    (h : v.special_inverse_set ![x, 1] (up t)) : v.special_inverse_set (ring_hom_commutes_with_aeval_auxiliary_constructions x A) (up fun i => eval t (A i)) := by
  rw [show (up fun i => eval t (A i)) = fun i => eval (up t) (map (algebraMap K (alg_closure K)) (A i)) from
    _root_.funext fun i => MvPolynomial.map_eval (algebraMap K (alg_closure K)) t (A i)]
  exact valuation_aeval_homogeneous_valuation_homogeneous_polynomials_3 h (fun i => (n.1 i).map _) n.2
theorem algebra_map_preserves_specialization_valuation_homogeneous_polynomials_3 {m : ℕ} (φ : P'.Φ →ₐ[alg_closure K] P.Φ) {O' : surjective_valuation_structure (alg_closure K) P'.Φ} {z : P'.Φ} (h : FiniteDimAlgebraicClosure P' O' z) (d : is_eigenform_under_fixing_subgroup P')
    (ψ : homogeneous_injective_system K 1 m) (hψ : ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F 0 = ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F 1 * φ z) {S : Set (surjective_valuation_structure (alg_closure K) P.Φ)} {S' : Set (surjective_valuation_structure (alg_closure K) P'.Φ)}
    (hS : ∀ v ∈ S, project_x φ v ∈ S' ∧ stabilizer_of_fixed_point P' (project_x φ v)) : ψ.rational_point_structure (from_2 x S) (from_2 z S') := by
  rintro _ ⟨a, ⟨v, ratio_le_sum_cross, s⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.center_submodule d (hS v ratio_le_sum_cross).2
  have nat_index_eq := (homogeneous_injective_system.Q_to_B ψ).center_submodule s
  rw [show ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F = ring_hom_commutes_with_aeval_auxiliary_constructions x ψ.F 1 • fun i => φ (![z, 1] i) from
    _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)] at nat_index_eq
  obtain ⟨c, e⟩ := ((val_scaled_by_unit nat_index_eq).unique_2 ⟨hb.1, hb.2.elim fun u e => ⟨φ u, fun i => by
    simpa only [map_sub, map_mul, AlgHom.commutes] using (valuation_unit_equiv φ v _).2 (e i)⟩⟩).elim fun _ => scalar_proportionality_descends
  exact ⟨c, fun n => hb.1 (by rw [e, n, zero_smul]; exact _root_.funext fun _ => map_zero _), b,
    ⟨_, (hS v ratio_le_sum_cross).1, hb⟩, e⟩

end
end height_chain_conjectures.C
