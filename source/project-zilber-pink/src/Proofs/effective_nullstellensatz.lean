import Proofs.algebraic_independence_transfer_3
import Proofs.coordinate_height_dichotomy

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.effective_nullstellensatz_bound
open Polynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds

theorem scaled_product_sum {κ : Type} [Fintype κ] {w : κ → ℕ} (hw : Function.Injective w) {Y : ℕ} (hY : ∀ i, w i ≤ Y) (s : Finset (κ → ℂ))
    (hs : s.card ≤ Y) : ∃ a : Fin (Y * Y + 1), ∀ v ∈ s, ∑ i, ((a : ℕ) : ℂ) ^ w i * v i = 0 → v = 0 := by
  classical
  by_contra! h
  let q := fun v : κ → ℂ => ∑ i, monomial (w i) (v i)
  have h1 : ∀ v i, (q v).coeff (w i) = v i := fun v i => by simp [q, coeff_monomial, hw.eq_iff]
  have h2 : (∏ v ∈ s.erase 0, q v).natDegree ≤ Y * Y := (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ Y fun v _ =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (hY i)).trans
      (Nat.mul_le_mul_right Y (Finset.card_erase_le.trans hs)))
  have h3 : ∏ v ∈ s.erase 0, q v = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun a : Fin (Y * Y + 1) => ((a : ℕ) : ℂ))
    (Nat.cast_injective.comp Fin.val_injective) (fun a => by
      obtain ⟨v, v1, v2, v3⟩ := h a
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨v3, v1⟩) (by simpa [q, eval_finset_sum, mul_comm] using v2)) (by simpa using Nat.lt_succ_of_le h2)
  obtain ⟨v, v1, v2⟩ := Finset.prod_eq_zero_iff.1 h3
  exact (Finset.mem_erase.1 v1).1 (funext fun i => (h1 v i).symm.trans (by rw [v2, coeff_zero]; rfl))
theorem is_pow_two_of_pow {Y : ℕ} (h : 2 ≤ Y) : (Y : ℝ) + 2 ≤ 2 ^ Y := by
  induction Y, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
theorem power_bounds {Y m j : ℕ} (h : 2 ≤ Y) (a : Fin (Y * Y + 1)) (hj : j ≤ Y) (hm : m ≤ Y) :
    ((a : ℕ) : ℝ) ^ j ≤ (2 ^ Y) ^ (2 * Y) ∧ (m : ℝ) * ((2 ^ Y) ^ (2 * Y) * 2 ^ Y) ≤ (2 ^ Y) ^ (2 * Y + 2) := by
  have h1 := is_pow_two_of_pow h
  have h2 : ((a : ℕ) : ℝ) ≤ Y * Y := by exact_mod_cast Nat.le_of_lt_succ a.2
  have h3 : (m : ℝ) ≤ Y := by exact_mod_cast hm
  have h4 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  generalize (2 : ℝ) ^ Y = u at h1
  refine ⟨(pow_le_pow_left₀ (by positivity) (show _ ≤ u ^ 2 by nlinarith) j).trans ?_, ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · rw [pow_succ' u (2 * Y + 1), pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
theorem multiset_prod_bound {s : Multiset ℝ} {V : ℝ} {Y : ℕ} (h : ∀ x ∈ s, 0 ≤ x ∧ x ≤ V) (hs : s.card ≤ Y) (hV : 1 ≤ V) : s.prod ≤ V ^ Y := by
  refine le_trans ?_ (pow_le_pow_right₀ hV hs)
  simpa using Multiset.prod_map_le_prod_map₀ (s := s) id (fun _ => V) (fun x hx => (h x hx).1) fun x hx => (h x hx).2
def effective_nullstellensatz_bound_2 (n c : ℕ) : Prop := ∀ (κ : Type) [Fintype κ] (P : κ → MvPolynomial (Fin n) ℤ) (Y : ℕ), 2 ≤ Y → Fintype.card κ ≤ Y →
  (∀ i, integer_matrix_properties (P i) Y (2 ^ Y)) → (∀ t : Fin n → ℂ, ∃ i, MvPolynomial.aeval t (P i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
    ∀ (F : Type) [Field F] (t : Fin n → F), (∀ i, MvPolynomial.aeval t (P i) = 0) → (N : F) = 0
theorem lift_to_extended_index : effective_nullstellensatz_bound_2 0 1 := fun κ _ P Y _ _ h1 h2 => by
  obtain ⟨i, hi⟩ := h2 0
  obtain ⟨m, hm⟩ := MvPolynomial.C_surjective (Fin 0) (P i)
  have := h1 i 0 1 le_rfl (by simp)
  rw [← hm] at hi this
  refine ⟨m.natAbs, Int.natAbs_pos.2 (by simpa using hi), ?_, fun F _ t h => ?_⟩
  · rw [pow_one, ← Nat.cast_le (α := ℝ), Nat.cast_natAbs]
    simpa using this
  · have := h i
    rw [← hm] at this
    rw [Nat.cast_natAbs]
    rcases abs_choice m with e | e <;> simpa [e] using this
theorem approximate_function {n c : ℕ} (ih : effective_nullstellensatz_bound_2 n c) : effective_nullstellensatz_bound_2 (n + 1) (7 * c + 2) := fun κ _ P Y hY hκ h1 h2 => by
  classical
  obtain ⟨i₀, hi⟩ := h2 0
  obtain ⟨e, N, triangular_action_conditions, e1, q_bracket_bound, pm_identity, ev_negation_identity⟩ := holds_free_lattice_evaluation.apply_equiv_x _ (P i₀) fun h => hi (by rw [h, map_zero])
  have dg : ∀ {G : MvPolynomial (Fin (n + 1)) ℤ} {B}, integer_matrix_properties G Y B → G.totalDegree ≤ Y := fun h => (form_preservation_diophantine.poly_q_is _ _ _ _ h).1
  have u1 := is_pow_two_of_pow hY
  have covering_property_fast_growing_bounds_algebraic : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have w_of_EE_identity : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let G := fun a : Fin (Y * Y + 1) => ∑ i, MvPolynomial.C ((a : ℕ) ^ w i : ℤ) * P i
  have h_main_conjunction : ∀ a, integer_matrix_properties (G a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (integer_matrix_properties.height_sum_le_bounded_arithmetic_instances_3 _ fun i _ => ((integer_matrix_properties.C _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (power_bounds hY a (w_of_EE_identity i) hκ).1) (by positivity))).mono le_rfl (power_bounds hY a le_rfl hκ).2
  let sh : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] (MvPolynomial (Fin (n + 1)) ℤ)[X] :=
    MvPolynomial.aeval fun i => C (.X i) + C (.C (e i : ℤ)) * X
  have s1 : ∀ (F : Type) [Field F] (x : Fin (n + 1) → F) (r : F) g, ((sh g).map (eval_ring_hom_transcendence_valuation_bounds_3 x)).eval r =
      MvPolynomial.aeval (fun i => x i + e i * r) g := fun F _ x r => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := ((evalRingHom r).comp (mapRingHom (eval_ring_hom_transcendence_valuation_bounds_3 x))).comp sh.toRingHom) (g := eval_ring_hom_transcendence_valuation_bounds_3 fun i => x i + e i * r) (by simp) (by simp [sh, eval_ring_hom_transcendence_valuation_bounds_3]))
  have s2 : ∀ x : Fin (n + 1) → ℂ, ∀ g, ((sh g).map (eval_ring_hom_transcendence_valuation_bounds_3 x)).natDegree ≤ g.totalDegree := fun x g => by
    have : (sh g).map (eval_ring_hom_transcendence_valuation_bounds_3 x) = MvPolynomial.aeval (fun i => C (e i : ℂ) * X + C (x i)) (g.map (Int.castRingHom ℂ)) :=
      Polynomial.funext fun r => by
        rw [s1, ← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
        simp [add_comm]
    rw [this]
    exact (MvPolynomial.aeval_natDegree_le _ (Finset.sup_mono (MvPolynomial.support_map_subset _ g)) _
      fun i => natDegree_linear_le).trans_eq (mul_one _)
  let R := fun a => MvPolynomial.aeval (R := ℤ) (Fin.cons 0 MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℤ)
    (resultant (sh (P i₀)) (sh (G a)) (P i₀).totalDegree Y)
  have bad_reduction_condition : ∀ (F : Type) [Field F] (x : Fin n → F) a, MvPolynomial.aeval x (R a) =
      eval_ring_hom_transcendence_valuation_bounds_3 (Fin.cons 0 x) (resultant (sh (P i₀)) (sh (G a)) (P i₀).totalDegree Y) := fun F _ x a => by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun y => MvPolynomial.aeval y _) (funext (Fin.cases (by simp) fun i => by simp))
  have f1 : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 x)).coeff (P i₀).totalDegree = N := fun x => by
    rw [coeff_map, pm_identity]; simp [eval_ring_hom_transcendence_valuation_bounds_3]
  have f2 : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 x)).natDegree = (P i₀).totalDegree := fun x =>
    natDegree_eq_of_le_of_coeff_ne_zero (s2 x _) (by rw [f1]; exact_mod_cast triangular_action_conditions)
  have l_fixes_vector_c : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 x)).roots.card ≤ Y := fun x =>
    (card_roots' _).trans ((f2 x).trans_le (dg (h1 i₀)))
  have galois_root_adjoin : ∀ (x : Fin n → ℂ) a, MvPolynomial.aeval x (R a) = N ^ Y * (((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 (Fin.cons 0 x))).roots.map
      fun r => MvPolynomial.aeval (fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r) (G a)).prod := fun x a => by
    rw [bad_reduction_condition, ← resultant_map_map, ← f2 (Fin.cons 0 x), resultant_eq_prod_eval _ _ _ ((s2 _ _).trans (dg (h_main_conjunction a)))
      (IsAlgClosed.splits _), leadingCoeff, f2, f1]
    simp only [← s1]
  have germ_valuation_axioms : ∀ k, integer_matrix_properties ((sh (P i₀)).coeff k) Y ((2 ^ Y) ^ (Y + 1)) := fun k => (ev_negation_identity _ _ (h1 i₀) k).mono le_rfl (by
    rw [pow_succ]; gcongr)
  have valuation_bounded_by_prime_power : ∀ a, integer_matrix_properties (R a) (Y ^ 7) (2 ^ Y ^ 7) := fun a x ρ r1 r2 => by
    have x1 : ∀ i, ‖(Fin.cons 0 x : Fin (n + 1) → ℂ) i‖ ≤ ρ := Fin.cases (by simpa using zero_le_one.trans r1) r2
    have n1 : ‖(N : ℂ)‖ ≤ (2 ^ Y) ^ (Y + 1) := by
      have := germ_valuation_axioms (P i₀).totalDegree 0 1 le_rfl (by simp)
      rw [pm_identity] at this
      simpa using this
    have shift_two : 1 ≤ ‖(N : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs triangular_action_conditions
    have minimum_exponential_sum_implies_zero_derivative : ρ ≤ ρ ^ Y := le_self_pow₀ r1 (by omega)
    have double_submodule_via_product : ∀ j, (1 : ℝ) ≤ (2 ^ Y) ^ j := fun j => one_le_pow₀ (by linarith)
    have v1 : (1 : ℝ) ≤ (2 ^ Y) ^ (Y + 3) * ρ ^ Y := one_le_mul_of_one_le_of_one_le (double_submodule_via_product _) (r1.trans minimum_exponential_sum_implies_zero_derivative)
    rw [galois_root_adjoin, norm_mul, norm_pow]
    generalize (Fin.cons 0 x : Fin (n + 1) → ℂ) = y at x1
    have scaling_factor_existence : ∀ r ∈ ((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 y)).roots, ‖r‖ ≤ (2 ^ Y) ^ (Y + 2) * ρ ^ Y := fun r hr => by
      have e0 := (isRoot_of_mem_roots hr).eq_zero
      rw [eval_eq_sum_range, f2, Finset.sum_range_succ, f1] at e0
      refine (root_norm_bound_transcendence_composite_result (c := fun k => ((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 y)).coeff k / N) (n := (P i₀).totalDegree) (double_submodule_via_product (Y + 1)) (r1.trans minimum_exponential_sum_implies_zero_derivative) ?_
        fun k hk => ?_).trans ?_
      · have : (N : ℂ) ≠ 0 := by exact_mod_cast triangular_action_conditions
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        rw [div_add' _ _ _ this, mul_comm, e0, zero_div]
      · rw [norm_div, coeff_map]
        exact (div_le_self (norm_nonneg _) shift_two).trans ((germ_valuation_axioms k y ρ r1 x1).trans
          (mul_le_mul_of_nonneg_left (le_self_pow₀ (r1.trans minimum_exponential_sum_implies_zero_derivative) (by omega)) (by positivity)))
      · have : ((P i₀).totalDegree : ℝ) ≤ Y := by exact_mod_cast dg (h1 i₀)
        rw [pow_succ' _ (Y + 1)]
        gcongr
        linarith
    have pt : ∀ r ∈ ((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 y)).roots, ∀ i, ‖y i + e i * r‖ ≤ (2 ^ Y) ^ (Y + 3) * ρ ^ Y := fun r hr i => by
      have a1 : (e i : ℝ) ≤ Y + 1 := by exact_mod_cast (e1 i).2.trans (Nat.succ_le_succ (dg (h1 i₀)))
      have a2 := ((x1 i).trans minimum_exponential_sum_implies_zero_derivative).trans (le_mul_of_one_le_left (by positivity) (double_submodule_via_product (Y + 2)))
      have a3 := mul_le_mul a1 (scaling_factor_existence r hr) (norm_nonneg _) (by positivity)
      have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_right u1 ((norm_nonneg _).trans a2)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, pow_succ' _ (Y + 2), mul_assoc]
      linarith
    refine bound_mono_real (B := 2 ^ (Y * ((Y + 1) * Y + (2 * Y + 2) * Y + (Y + 3) * Y * Y))) (D := Y * Y * Y) (by positivity)
      ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) n1 Y) (((show ‖_‖ = _ from map_multiset_prod (normHom (α := ℂ)) _).le.trans
        (multiset_prod_bound (V := (2 ^ Y) ^ (2 * Y + 2) * ((2 ^ Y) ^ (Y + 3) * ρ ^ Y) ^ Y) (Y := Y) ?_
          (by simpa using l_fixes_vector_c y) (one_le_mul_of_one_le_of_one_le (double_submodule_via_product _) (one_le_pow₀ v1)))))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)) r1 ?_ (pow_le_pow_right₀ one_le_two ?_)
    · simp only [Multiset.forall_mem_map_iff, normHom_apply]
      exact fun r hr => ⟨norm_nonneg _, h_main_conjunction a _ _ v1 (pt r hr)⟩
    · exact (pow_three' Y).ge.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
      ring_nf
      omega
  obtain ⟨N', n1, shift_two, degree_triple⟩ := ih _ R (Y ^ 7) (hY.trans (Nat.le_self_pow (by norm_num) Y)) (by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    rw [Fintype.card_fin]
    ring_nf
    omega) valuation_bounded_by_prime_power fun x => by
      obtain ⟨a, ha⟩ := scaled_product_sum (Fin.val_injective.comp (Fintype.equivFin κ).injective) w_of_EE_identity
        (((sh (P i₀)).map (eval_ring_hom_transcendence_valuation_bounds_3 (Fin.cons 0 x))).roots.toFinset.image fun r j =>
          MvPolynomial.aeval (fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r) (P j))
        (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (l_fixes_vector_c _)))
      refine ⟨a, ?_⟩
      rw [galois_root_adjoin]
      refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast triangular_action_conditions)) (Multiset.prod_ne_zero fun h => ?_)
      obtain ⟨r, hr, h⟩ := Multiset.mem_map.1 h
      obtain ⟨j, hj⟩ := h2 fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r
      exact hj (congrFun (ha _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 hr)) (by simpa [G] using h)) j)
  refine ⟨e 0 * N', Nat.mul_pos (e1 0).1 n1, ?_, fun F _ t ht => ?_⟩
  · have a1 : e 0 ≤ 2 ^ Y := (e1 0).2.trans ((Nat.succ_le_succ (dg (h1 i₀))).trans Nat.lt_two_pow_self)
    refine (Nat.mul_le_mul a1 shift_two).trans ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right two_pos ?_))
    have := Nat.one_le_pow (7 * c) Y (by omega)
    rw [← pow_mul, pow_add]
    nlinarith [Nat.mul_le_mul this hY, Nat.mul_le_mul (Nat.mul_le_mul this hY) hY]
  · rw [Nat.cast_mul, mul_eq_zero, or_iff_not_imp_left]
    refine fun e0 => degree_triple F (fun i => t i.succ - e i.succ * (t 0 / e 0)) fun a => ?_
    have cancellation_mod_three : (sh (G a)).natDegree ≤ Y := natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
      MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (MvPolynomial.funext fun x => by
        have := coeff_eq_zero_of_natDegree_lt (((s2 x _).trans (dg (h_main_conjunction a))).trans_lt hk)
        rw [coeff_map] at this
        rw [map_zero, map_zero, MvPolynomial.eval_map, ← this]
        rfl)
    obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (sh (P i₀)) (sh (G a)) q_bracket_bound.le cancellation_mod_three (Or.inr (by omega))
    have := congrArg (fun f => (f.map (eval_ring_hom_transcendence_valuation_bounds_3 (Fin.cons 0 fun i => t i.succ - e i.succ * (t 0 / e 0)))).eval (t 0 / e 0)) h
    have e2 : (fun i => (Fin.cons 0 fun i => t i.succ - e i.succ * (t 0 / e 0) : Fin (n + 1) → F) i + e i * (t 0 / e 0)) = t :=
      funext (Fin.cases (by simp [mul_div_cancel₀ _ e0]) fun i => by simp)
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, s1, e2, map_C, eval_C] at this
    rw [bad_reduction_condition, ← this]
    simp [G, ht]
theorem bound_exists_for_all_n (n : ℕ) : ∃ c, effective_nullstellensatz_bound_2 n c := Nat.rec ⟨1, lift_to_extended_index⟩ (fun _ ⟨_, h⟩ => ⟨_, approximate_function h⟩) n

theorem rational_theta_series : growth_bound_analytic_matrix_symplectic := fun n => (bound_exists_for_all_n n).elim fun c h => ⟨5 * c, fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (kernel_sub T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (kernel_sub T) (Set.range x)
  haveI : FiniteDimensional (kernel_sub T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have x_i_in_e : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have w_of_EE_identity : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have one_le_y_x : ∀ a, lattice_reindexing_linear_maps T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 _ fun i _ => ((lattice_reindexing_linear_maps.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (power_bounds hY a (w_of_EE_identity i) hκ).1) (by positivity))).mono le_rfl (power_bounds hY a le_rfl hκ).2
  have y2 : ∀ a, degree_2 T (y a) ≤ Y := fun a => by
    haveI : Module.Free (kernel_sub T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (x_i_in_e i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have h_zero_set_cover : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * val φ (v i) := fun F _ A φ v boolean_component_weight a => by
    rw [val_phi_finset_sum φ _ fun i _ => mul_mem (natCast_mem _ _) (boolean_component_weight i)]
    exact Finset.sum_congr rfl fun i _ => by rw [val_map_mul φ (natCast_mem _ _) (boolean_component_weight i), val_phi_nat_cast, Nat.cast_pow]
  choose p p1 p2 two_pow_le_ack_three pow_four_le_two_pow using fun a => holds_free_lattice_evaluation.p_gt_three _ L T hT (y a) (one_le_y_x a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, integer_matrix_properties ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (pow_four_le_two_pow a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (one_le_y_x a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have abs_le_one_cases : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (algebraic_extension_properties.h_nonzero _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := scaled_product_sum (Fin.val_injective.comp (Fintype.equivFin κ).injective) w_of_EE_identity
      (Finset.univ.image fun (ι : E →ₐ[kernel_sub T] L) i => val φ (ι ⟨x i, x_i_in_e i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (kernel_sub T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (algebraic_extension_properties.h_nonzero _ L T hT ℂ).2 φ ((p a).map (eval_ring_hom_transcendence_valuation_bounds_3 T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact aeval_in_subfield _ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show val φ (eval_ring_hom_transcendence_valuation_bounds_3 T _) = _ from val_phi_aeval φ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := conjugates_as_galois_orbit (K := kernel_sub T) (y a)
    rw [two_pow_le_ack_three, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ integral_closure_with_rationals T) => ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((for_all_F_S _ (h1 i).val_in_ring_of_int).trans (for_all_F_S φ (g1 _ (h1 i).val_in_ring_of_int)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (h_zero_set_cover ℂ _ φ _ (fun i => g1 _ (h1 i).val_in_ring_of_int) a).symm.trans r2
  obtain ⟨N, n1, shift_two, degree_triple⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 abs_le_one_cases
  refine ⟨N, n1, pow_mul Y 5 c ▸ shift_two, fun 𝔪 h_ne_top_2 hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (over_element_in_subring T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have combined_map_normalized_theta_component : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (over_element_in_subring T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (combined_map_normalized_theta_component _).1 ((map_natCast ψ N).trans (degree_triple _ (fun i => val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (y a) = 0 := by rw [← eval_map, two_pow_le_ack_three, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, eval_ring_hom_transcendence_valuation_bounds_3 T ((p a).coeff k) ∈ over_element_in_subring T := fun k => aeval_in_subfield _ (T_i_in T) _
  have g_inverse_lipschitz : val ψ (y a) = 0 := (h_zero_set_cover _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [for_all_F_S ψ (h1 i).1, (combined_map_normalized_theta_component _).2 (hx i _), mul_zero])
  have eventually_property_c_at_top := congrArg (val ψ) e1
  rw [eval₂_eq_sum_range, val_phi_finset_sum ψ _ fun k _ => mul_mem (e2 k) (pow_mem (one_le_y_x a).1 k), Finset.sum_range_succ'] at eventually_property_c_at_top
  simp only [val_map_mul ψ (e2 _) (pow_mem (one_le_y_x a).1 _), val_map_pow ψ (one_le_y_x a).1, g_inverse_lipschitz] at eventually_property_c_at_top
  rw [← val_phi_aeval ψ (T_i_in T)]
  simpa using eventually_property_c_at_top⟩

end almost_complex_lattice_automorphic.H.effective_nullstellensatz_bound
