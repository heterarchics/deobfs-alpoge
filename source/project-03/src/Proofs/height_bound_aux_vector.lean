module
public import Proofs.height_bound_definitions
public import Proofs.normalized_height_finite_places
public import Proofs.sup_height_coordinate_bound
public import Proofs.log_height_submultiplicativity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem infinite_place_neg_one_unit (w : InfinitePlace K) : w (-1) = 1 := by
  rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]

private theorem finite_place_neg_one_unit (v : FinitePlace K) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

private theorem sum_of_aux_vector_is_zero {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ j, cons_neg_one_mul a x j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [cons_neg_one_mul, h]

private theorem aux_vector_has_nonzero_subsums {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hI : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) :
    no_proper_subsum_zero (cons_neg_one_mul a x) := by
  classical
  have tail : ∀ J : Finset (Fin (n + 1)), J.Nonempty → (0 : Fin (n + 1)) ∉ J →
      ∑ j ∈ J, cons_neg_one_mul a x j ≠ 0 := by
    intro J left_kernel_of_one_minus_eps h0
    have hinj : Set.InjOn Fin.succ (Fin.succ ⁻¹' (J : Set (Fin (n + 1)))) :=
      (Fin.succ_injective n).injOn
    rw [← Finset.sum_preimage Fin.succ J hinj (cons_neg_one_mul a x)
      (fun j hj hr => absurd (Set.mem_range.2 (Fin.exists_succ_eq.2 fun h' => h0 (h' ▸ hj))) hr)]
    simp only [cons_neg_one_mul, Fin.cons_succ]
    apply hI
    obtain ⟨j, hj⟩ := left_kernel_of_one_minus_eps
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h' : j = 0 => h0 (h' ▸ hj)
    exact ⟨i, Finset.mem_preimage.2 hj⟩
  intro I hI0 smul_is_unit_submodule
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · have hc : (Iᶜ).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => smul_is_unit_submodule ((Finset.compl_eq_empty_iff I).1 he)
    have hc0 : (0 : Fin (n + 1)) ∉ Iᶜ := by simpa [Finset.mem_compl] using h0
    have hs : ∑ j ∈ I, cons_neg_one_mul a x j + ∑ j ∈ Iᶜ, cons_neg_one_mul a x j = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact sum_of_aux_vector_is_zero a x h
    intro house_zero_eq_zero_house_function_and_theta_polynomials
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, zero_add] at hs
    exact tail _ hc hc0 hs
  · exact tail I hI0 h0

private theorem invariant_under_negation_height_and_lattice_definitions {n : ℕ} (a : Fin n → K) :
    degree_weight_finsupp (Fin.cons (-1) a : Fin (n + 1) → K) = degree_weight_finsupp (Fin.cons 1 a : Fin (n + 1) → K) := by
  have hw : ∀ w : InfinitePlace K,
      infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons (-1) a : Fin (n + 1) → K) = infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro w
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [infinite_place_neg_one_unit]
    · simp
  have boolean_component_weight : ∀ v : FinitePlace K,
      finite_place_sup_norm v (Fin.cons (-1) a : Fin (n + 1) → K) = finite_place_sup_norm v (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro v
    unfold finite_place_sup_norm
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finite_place_neg_one_unit]
    · simp
  simp only [degree_weight_finsupp, height_product_height_and_lattice_definitions, hw, boolean_component_weight]

private theorem height_bound_via_aux_vector {n : ℕ} (a x : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    height_with_unity_prepended x ≤ degree_weight_finsupp (cons_neg_one_mul a x) + n * height_with_unity_prepended a := by
  have ha' : ∀ i, (Fin.cons (-1) a : Fin (n + 1) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using ha j
  have h := (valuation_submultiplicativity_holds K n (Fin.cons (-1) a) (Fin.cons 1 x) ha').2
  have e : (fun i => (Fin.cons (-1) a : Fin (n + 1) → K) i * (Fin.cons 1 x : Fin (n + 1) → K) i) =
      cons_neg_one_mul a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [cons_neg_one_mul]
  rw [e, invariant_under_negation_height_and_lattice_definitions] at h
  exact h

private theorem ite_le_bound {P : Prop} [Decidable P] {N G : ℝ} (hG : P → N ≤ G) (h_min_spec : 0 ≤ G) :
    (if P then N else 0) ≤ G := by
  split_ifs with h
  exacts [hG h, h_min_spec]

private theorem height_bound_with_finite_places_height_and_lattice_definitions {n : ℕ} (T : Finset (FinitePlace K)) (a x : Fin n → K)
    (hx : ∀ i, unit_outside_finite_places T (x i)) (ha : ∀ i, a i ≠ 0) :
    normalized_place_height (cons_neg_one_mul a x) ≤ Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ) + 2 * n * height_with_unity_prepended a := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let N : FinitePlace K → ℝ := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have valuation_bound_submodule_2 : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  let seq_q_param_toM : FinitePlace K → ℝ := fun v => if v ∈ T then N v else 0
  let g : Fin n → FinitePlace K → ℝ := fun i v => if v (a i) ≠ 1 then N v else 0
  have hg0 : ∀ i v, 0 ≤ g i v := fun i v => by
    dsimp only [g]
    split_ifs
    exacts [valuation_bound_submodule_2 v, le_rfl]
  have valuation_subring_integral_2 : ∀ v, 0 ≤ seq_q_param_toM v := fun v => by
    dsimp only [seq_q_param_toM]
    split_ifs
    exacts [valuation_bound_submodule_2 v, le_rfl]
  have h_min_spec : ∀ v, 0 ≤ seq_q_param_toM v + ∑ i, g i v := fun v =>
    add_nonneg (valuation_subring_integral_2 v) (Finset.sum_nonneg fun i _ => hg0 i v)
  have hgs : ∀ i, Function.HasFiniteSupport (g i) := by
    intro i
    have hS : (Function.mulSupport fun v : FinitePlace K => v (a i)).Finite :=
      FinitePlace.hasFiniteMulSupport (ha i)
    refine hS.subset fun v boolean_component_weight => ?_
    by_contra h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h
    exact boolean_component_weight (by simp [g, h])
  have hTs : Function.HasFiniteSupport seq_q_param_toM := by
    refine T.finite_toSet.subset fun v boolean_component_weight => ?_
    by_contra h
    have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
    exact boolean_component_weight (by simp [seq_q_param_toM, h'])
  have h_finite_support : Function.HasFiniteSupport fun v => ∑ i, g i v :=
    Function.HasFiniteSupport.sum (fun i => hgs i) Finset.univ
  have h_q_2 : Function.HasFiniteSupport fun v => seq_q_param_toM v + ∑ i, g i v := hTs.add h_finite_support
  have key : ∀ v : FinitePlace K, (∃ i j, v (cons_neg_one_mul a x i) ≠ v (cons_neg_one_mul a x j)) →
      N v ≤ seq_q_param_toM v + ∑ i, g i v := by
    intro v kernel_nonzero
    by_cases hT : v ∈ T
    · have e : seq_q_param_toM v = N v := if_pos hT
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i v
      linarith
    · have hex : ∃ i, v (a i) ≠ 1 := by
        by_contra cubic_diophantine_bound_for_helper_fn
        push_neg at cubic_diophantine_bound_for_helper_fn
        obtain ⟨i, j, hij⟩ := kernel_nonzero
        have h1 : ∀ k, v (cons_neg_one_mul a x k) = 1 := by
          intro k
          refine Fin.cases ?_ (fun m => ?_) k
          · simp [cons_neg_one_mul, finite_place_neg_one_unit]
          · simp [cons_neg_one_mul, cubic_diophantine_bound_for_helper_fn m, (hx m).2 v hT]
        exact hij (by rw [h1, h1])
      obtain ⟨i, hi⟩ := hex
      have e : g i v = N v := if_pos hi
      have := Finset.single_le_sum (f := fun k => g k v) (fun k _ => hg0 k v) (Finset.mem_univ i)
      linarith [valuation_subring_integral_2 v]
  have h_cutoff_estimate : ∑ᶠ v, seq_q_param_toM v = Real.log (product_abs_norms_finite_places T) := by
    rw [finsum_eq_sum_of_support_subset seq_q_param_toM (s := T) fun v boolean_component_weight => ?_]
    · rw [product_abs_norms_finite_places, Real.log_prod fun v _ => ?_]
      · exact Finset.sum_congr rfl fun v boolean_component_weight => if_pos boolean_component_weight
      · have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        exact Nat.cast_ne_zero.2 (by omega)
    · by_contra h
      have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
      exact boolean_component_weight (by simp [seq_q_param_toM, h'])
  have hgi : ∀ i, ∑ᶠ v, g i v ≤ 2 * height_with_unity_prepended a * (Module.finrank ℚ K : ℝ) := by
    intro i
    have h5 := (height_function_properties_main K).2.2.2.2 (a i) (ha i)
    have hc := coordinate_height_le_total_height K n a i
    rw [div_le_iff₀ hd] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  unfold normalized_place_height
  rw [div_le_iff₀ hd]
  refine le_trans (finsum_le_finsum ?_ h_q_2 fun v => ite_le_bound (key v) (h_min_spec v)) ?_
  · refine h_q_2.subset fun v boolean_component_weight => ?_
    by_contra h
    have h0 : seq_q_param_toM v + ∑ i, g i v = 0 := by simpa using h
    apply boolean_component_weight
    dsimp only
    split_ifs with hP
    · have := key v hP
      have norm_times_unit : N v = Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := rfl
      linarith [valuation_bound_submodule_2 v]
    · rfl
  rw [finsum_add_distrib hTs h_finite_support, h_cutoff_estimate,
    finsum_sum_comm Finset.univ (fun v i => g i v) fun i _ => hgs i]
  have hsum : ∑ i, ∑ᶠ v, g i v ≤ ∑ _i : Fin n, 2 * height_with_unity_prepended a * (Module.finrank ℚ K : ℝ) :=
    Finset.sum_le_sum fun i _ => hgi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ) + 2 * n * height_with_unity_prepended a) * (Module.finrank ℚ K : ℝ) =
      Real.log (product_abs_norms_finite_places T) + n * (2 * height_with_unity_prepended a * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  rw [e]
  linarith

theorem main_theorem_instance_height_and_lattice_definitions : height_bound_statement_height_and_lattice_definitions := by
  intro K _ _ n T a x hx hsum hI
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hI {i} (Finset.singleton_nonempty i) (by simp [h0])
  exact ⟨aux_vector_has_nonzero_subsums a x hsum hI, height_bound_with_finite_places_height_and_lattice_definitions T a x hx ha,
    height_bound_via_aux_vector a x ha⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
