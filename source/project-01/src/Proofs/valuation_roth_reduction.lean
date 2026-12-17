import Proofs.number_field_height_data
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open NumberField Height Module E291425 ENNReal
noncomputable section

section
variable {ι ι' B κ : Type} [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ]
def bounded_log_height_condition_reduction_valuation_roth (j : B → dual_algebraic_closure_Q) (u : B → κ → dual_algebraic_closure_Q) (c : ℝ) : Prop := ∃ (K : number_field_data) (j' : B → K.F) (u' : B → κ → K.F),
  (∀ β, j β = j' β) ∧ (∀ β i, u β i = u' β i) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
    ∀ a b, height_correction_sum (fun w => Real.log (hermitian_norm w)) j' u' a b ≤ c * finrank ℚ K.F
theorem trivial_bounded_log_height : bounded_log_height_condition_reduction_valuation_roth (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨number_field_data.gen fun _ : Unit => 1, fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ _ => rfl,
  fun _ => ⟨one_ne_zero, fun _ => one_ne_zero⟩, fun a b => by simp [height_correction_sum]⟩
theorem sup_weight_positive {F : Type} [Field F] (w : F → ℝ) (hw : ∀ x, x ≠ 0 → 0 < w x) {a : ι → F} (ha : a ≠ 0) :
    0 < ⨆ i, w (a i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact (hw _ hi).trans_le (le_ciSup (f := fun i => w (a i)) (Finite.bddAbove_range _) i)
theorem finite_place_bounded_by_one_reduction_valuation_roth {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N : ℕ) : w N ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (w.add_le _ _).trans (max_le ih (map_one w).le)
theorem unit_at_cofinite_places_reduction_valuation_roth {F : Type} [Field F] [NumberField F] (j : B → F) (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) :
    ∀ᶠ w : FinitePlace F in Filter.cofinite, ∀ β, w (j β) = 1 ∧ ∀ i, w (u β i) = 1 :=
  Filter.eventually_all.2 fun β => (Filter.eventually_cofinite.2 (finite_nonunit_places (h0 β).1)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_cofinite.2 (finite_nonunit_places ((h0 β).2 i)))
theorem height_inequality_with_finite_sets {F : Type} [Field F] [NumberField F] {a : ι → F} {b : ι' → F} (ha : a ≠ 0) (hb : b ≠ 0) (j : B → F)
    (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) (c : ℝ) (hc : ∀ a b, height_correction_sum mapped_generator j u a b ≤ c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace F, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ w : FinitePlace F, ∃ β, w N * ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) (W W' : Finset (FinitePlace F))
    (hW : ∀ w ∈ W, ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (finite_place_conductor w : F) ^ (r + M)) * ⨆ i, w (b i))
    (hW' : ∀ w ∉ W', ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) :
    logHeight a + M * ∑ w ∈ W, mapped_generator w ≤ logHeight b + r * c + 2 * finrank ℚ F * Real.log N + r * ∑ w ∈ W', mapped_generator w := by
  classical
  have theta_nonvanishing_bound : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have poly_f : (0 : ℝ) ≤ r := r.cast_nonneg
  have key : ∀ w : FinitePlace F, ∃ β, Real.log (⨆ i, w (a i)) + M * (if w ∈ W then mapped_generator w else 0) ≤
      Real.log (⨆ i, w (b i)) + r * (Real.log (w (j β)) - if ∃ i, w (u β i) ≠ 1 then mapped_generator w else 0) - Real.log (w N) +
        r * (if w ∈ W' then mapped_generator w else 0) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := sup_weight_positive w p ha
    have pb := sup_weight_positive w p hb
    have integral_operator_analytic := (log_value_bounds w).2.2.le
    have s_eq_lam := Real.log_nonpos (p _ theta_nonvanishing_bound).le (finite_place_bounded_by_one_reduction_valuation_roth w N)
    have e1 : ∀ β, r * (if ∃ i, w (u β i) ≠ 1 then mapped_generator w else 0) ≤ r * mapped_generator w := fun β =>
      mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, integral_operator_analytic]) poly_f
    have e2 : 0 ≤ r * (if w ∈ W' then mapped_generator w else 0) := mul_nonneg poly_f (by split_ifs; exacts [integral_operator_analytic, le_rfl])
    by_cases h1 : w ∈ W
    · obtain ⟨β, h⟩ := hW w h1
      have c0 := p _ (Nat.cast_ne_zero.2 (finite_place_distinguished_prime w).1.ne_zero)
      have ring_int_embedding := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_mul, map_pow, map_pow, Real.log_mul (by positivity) pb.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show Real.log (w (finite_place_conductor w : F)) = -mapped_generator w from (neg_neg _).symm] at h
      refine ⟨β, ?_⟩
      rw [if_pos h1]; push_cast at h; linarith [e1 β]
    rw [if_neg h1]
    by_cases h2 : w ∈ W'
    · obtain ⟨β, h⟩ := hf w
      have ring_int_embedding := p _ (h0 β).1
      replace h := Real.log_le_log (mul_pos (p _ theta_nonvanishing_bound) pa) h
      rw [map_pow, Real.log_mul (p _ theta_nonvanishing_bound).ne' pa.ne', Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_pos h2]; linarith [e1 β]
    · obtain ⟨β, hu, h⟩ := hW' w h2
      have ring_int_embedding := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_pow, Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_neg fun ⟨i, e⟩ => e (hu i)]; linarith
  choose β hβ using key
  choose α hα using hi
  have infinite_place_nat_eq_id : ∀ v : InfinitePlace F, v N = N := fun v => by rw [← v.norm_embedding_eq]; simp
  have inf : ∀ v : InfinitePlace F, v.mult * Real.log (⨆ i, v (a i)) ≤ v.mult * Real.log (v N) +
      r * (v.mult * Real.log (v (j (α v)))) + v.mult * Real.log (⨆ i, v (b i)) := fun v => by
    have p : ∀ x, x ≠ 0 → 0 < v x := fun x => InfinitePlace.pos_iff.2
    have pb := sup_weight_positive v p hb
    have ring_int_embedding := p _ (h0 (α v)).1
    have h := Real.log_le_log (sup_weight_positive v p ha) (hα v)
    rw [map_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
    rw [infinite_place_nat_eq_id]; linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.mult)]
  obtain ⟨fa, a_prime_decomposition⟩ := log_height_decomposition_reduction_valuation_roth ha
  obtain ⟨fb, b_prime_decomposition⟩ := log_height_decomposition_reduction_valuation_roth hb
  have fj := Filter.eventually_cofinite.1 (unit_at_cofinite_places_reduction_valuation_roth j u h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union
    (fj.union (finite_nonunit_places theta_nonvanishing_bound))).union (W.finite_toSet.union W'.finite_toSet)).exists_finset
  have denominator_bound_bound_expression_positivity := product_formula_logs_reduction_valuation_roth theta_nonvanishing_bound
  have moment_generating_function := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at a_prime_decomposition
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at b_prime_decomposition
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, Real.log_one]))))] at denominator_bound_bound_expression_positivity
  rw [height_correction_sum, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at moment_generating_function
  replace moment_generating_function : ∑ v : InfinitePlace F, v.mult * Real.log (v (j (α v))) +
    ∑ w ∈ S, (Real.log (w (j (β w))) - if ∃ i, w (u (β w) i) ≠ 1 then mapped_generator w else 0) ≤ c := by convert moment_generating_function
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => inf v
  have main_theorem_chain_2_main_implication_chains : ∑ v : InfinitePlace F, v.mult * Real.log (v N) = finrank ℚ F * Real.log N := by
    simp only [infinite_place_nat_eq_id]; rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inl h)),
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inr h))] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  linarith [mul_le_mul_of_nonneg_left moment_generating_function poly_f]
theorem number_field_data.exists_common_valuation_element (K : number_field_data) (O : proper_valuation_subring) (a : ι → K.F) : ∃ x : K.F, ⨆ i, K.project_x O (a i) = K.project_x O x ∧
    value_group_of_family O.1 (fun i => (a i : dual_algebraic_closure_Q)) = O.v x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp, by simp [value_group_of_family]; rfl⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => K.project_x O (a i)
  exact ⟨a i, le_antisymm (ciSup_le hi) (le_ciSup (f := fun i => K.project_x O (a i)) (Finite.bddAbove_range _) i),
    le_antisymm (Finset.sup_le fun j _ => (K.finite_place_map_le_iff_valuation_le O _ _).1 (hi j))
      (Finset.le_sup (f := fun i => O.v (a i)) (Finset.mem_univ i))⟩
theorem number_field_data.valuation_inequality_equivalence_reduction_valuation_roth (K : number_field_data) (O : proper_valuation_subring) (a : ι → K.F) (b : ι' → K.F) (x y : K.F) :
    K.project_x O x * ⨆ i, K.project_x O (a i) ≤ K.project_x O y * ⨆ i, K.project_x O (b i) ↔
      O.v x * value_group_of_family O.1 (fun i => (a i : dual_algebraic_closure_Q)) ≤ O.v y * value_group_of_family O.1 fun i => (b i : dual_algebraic_closure_Q) := by
  obtain ⟨a', h1, h2⟩ := K.exists_common_valuation_element O a
  obtain ⟨b', h3, h4⟩ := K.exists_common_valuation_element O b
  rw [h1, h2, h3, h4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact K.finite_place_map_le_iff_valuation_le O _ _
theorem bounded_log_height_condition_reduction_valuation_roth.lift {j : B → dual_algebraic_closure_Q} {u : B → κ → dual_algebraic_closure_Q} {c : ℝ} (hc : bounded_log_height_condition_reduction_valuation_roth j u c) (K₁ : number_field_data) :
    ∃ (K : number_field_data) (j' : B → K.F) (u' : B → κ → K.F), K₁.F ≤ K.F ∧ (j = fun β => (j' β : dual_algebraic_closure_Q)) ∧
      (u = fun β i => (u' β i : dual_algebraic_closure_Q)) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
      ∀ a b, height_correction_sum mapped_generator j' u' a b ≤ c * finrank ℚ K.F := by
  obtain ⟨K₀, j', u', hj, hu, h0, h⟩ := hc
  let : Algebra K₀.F (K₀.sup_2 K₁).F :=
    (IntermediateField.inclusion (le_sup_left : K₀.F ≤ (K₀.sup_2 K₁).F)).toRingHom.toAlgebra
  refine ⟨K₀.sup_2 K₁, fun β => algebraMap K₀.F _ (j' β), fun β i => algebraMap K₀.F _ (u' β i), le_sup_right, funext hj,
    funext₂ hu, fun β => ⟨(map_ne_zero _).2 (h0 β).1, fun i => (map_ne_zero _).2 ((h0 β).2 i)⟩, fun a b =>
      (chowla_number_bound_scales j' u' h0 _ h a b).trans_eq ?_⟩
  rw [← finrank_mul_finrank ℚ K₀.F (K₀.sup_2 K₁).F]; push_cast; ring
theorem height_inequality_enumerated {a : ι → dual_algebraic_closure_Q} {b : ι' → dual_algebraic_closure_Q} (ha : a ≠ 0) {j : B → dual_algebraic_closure_Q} {u : B → κ → dual_algebraic_closure_Q} {c : ℝ}
    (hc : bounded_log_height_condition_reduction_valuation_roth j u c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace dual_algebraic_closure_Q, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ O : proper_valuation_subring, ∃ β, O.v N * value_group_of_family O.1 a ≤ O.v (j β ^ r) * value_group_of_family O.1 b) :
    ENNReal.ofReal (weighted_sum_sieve_parameters_and_approximation a) + M * matrix_content {O | ∃ β, value_group_of_family O.1 a ≤ O.v (j β ^ r * (O.negation_equiv : dual_algebraic_closure_Q) ^ (r + M)) * value_group_of_family O.1 b} ≤
      ENNReal.ofReal (weighted_sum_sieve_parameters_and_approximation b + r * c + 2 * Real.log N) +
        r * matrix_content {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ value_group_of_family O.1 a ≤ O.v (j β ^ r) * value_group_of_family O.1 b} := by
  classical
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty (InfinitePlace dual_algebraic_closure_Q) := ⟨.mk (IsAlgClosed.lift (R := ℚ) (S := dual_algebraic_closure_Q) (M := ℂ)).toRingHom⟩
    obtain ⟨β, h⟩ := hi v
    simpa using (sup_weight_positive v (fun x => InfinitePlace.pos_iff.2) ha).trans_le h
  obtain ⟨K, j, u, hK, rfl, rfl, h0, hc⟩ := hc.lift ((number_field_data.gen a).sup_2 (number_field_data.gen b))
  obtain ⟨a, rfl⟩ : ∃ a' : ι → K.F, a = fun i => (a' i : dual_algebraic_closure_Q) :=
    ⟨fun i => ⟨a i, hK ((le_sup_left : (number_field_data.gen a).F ≤ _) (number_field_data.mem_3 a i))⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ι' → K.F, b = fun i => (b' i : dual_algebraic_closure_Q) :=
    ⟨fun i => ⟨b i, hK ((le_sup_right : (number_field_data.gen b).F ≤ _) (number_field_data.mem_3 b i))⟩, rfl⟩
  replace ha : a ≠ 0 := by rintro rfl; exact ha rfl
  replace hb : b ≠ 0 := by rintro rfl; exact hb rfl
  have one : ∀ {τ : Type} [Fintype τ] {x : τ → K.F}, x ≠ 0 → ∀ᶠ w : FinitePlace K.F in Filter.cofinite, ⨆ i, w (x i) = 1 :=
    fun hx => Filter.eventually_cofinite.2 ((log_height_decomposition_reduction_valuation_roth hx).1.subset fun w h e =>
      h (Real.eq_one_of_pos_of_log_eq_zero (sup_weight_positive w (fun x => FinitePlace.pos_iff.2) hx) e))
  have gt_implies_trivial_gt := Filter.eventually_cofinite.1 ((unit_at_cofinite_places_reduction_valuation_roth j u h0).and ((one ha).and (one hb)))
  have dom : ∀ O (y : K.F), ⨆ i, K.project_x O (a i) ≤ K.project_x O y * ⨆ i, K.project_x O (b i) ↔
      value_group_of_family O.1 (fun i => (a i : dual_algebraic_closure_Q)) ≤ O.v y * value_group_of_family O.1 fun i => (b i : dual_algebraic_closure_Q) := fun O y => by
    simpa using K.valuation_inequality_equivalence_reduction_valuation_roth O a b 1 y
  have un : ∀ O (y : K.F), K.project_x O y = 1 ↔ O.v y = 1 := fun O y => by
    simpa [le_antisymm_iff] using and_congr (K.finite_place_map_le_iff_valuation_le O y 1) (K.finite_place_map_le_iff_valuation_le O 1 y)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  have weight_nonneg_weighted_summability_and_module_lift : ∀ W, 0 ≤ K.wt W := fun W => div_nonneg (Finset.sum_nonneg fun w _ => (log_value_bounds w).2.2.le) d0.le
  obtain ⟨W, hW, h_finset_exists⟩ : ∃ W : Finset (FinitePlace K.F), (∀ w ∈ W, ∃ β,
      ⨆ i, w (a i) ≤ w (j β ^ r * (finite_place_conductor w : K.F) ^ (r + M)) * ⨆ i, w (b i)) ∧ M * matrix_content {O | ∃ β,
        value_group_of_family O.1 (fun i => (a i : dual_algebraic_closure_Q)) ≤ O.v ((j β : dual_algebraic_closure_Q) ^ r * (O.negation_equiv : dual_algebraic_closure_Q) ^ (r + M)) *
          value_group_of_family O.1 fun i => (b i : dual_algebraic_closure_Q)} = M * ENNReal.ofReal (K.wt W) := by
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨∅, by simp, by simp⟩
    have : {w : FinitePlace K.F | ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (finite_place_conductor w : K.F) ^ (r + M)) * ⨆ i, w (b i)}.Finite :=
      gt_implies_trivial_gt.subset fun w ⟨β, h⟩ e => by
        rw [e.2.1, e.2.2, map_mul, map_pow, map_pow, (e.1 β).1, one_pow, one_mul, mul_one] at h
        exact (pow_lt_one₀ (apply_nonneg _ _) (((finite_place_distinguished_prime w).2 _).2 dvd_rfl) (by omega)).not_ge h
    refine ⟨this.toFinset, fun w h => this.mem_toFinset.1 h, ?_⟩
    rw [← measure_of_finite_places_set]
    congr 3 with O
    rw [this.mem_toFinset]
    refine exists_congr fun β => ?_
    rw [dom, K.finite_place_map_underlying_prime_eq]; simp
  obtain ⟨β₀, -⟩ := hf (Classical.arbitrary proper_valuation_subring)
  have f' : {w : FinitePlace K.F | ¬ ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)}.Finite :=
    gt_implies_trivial_gt.subset fun w h e => h ⟨β₀, (e.1 _).2, by rw [e.2.1, e.2.2, map_pow, (e.1 _).1, one_pow, one_mul]⟩
  have continuous_val_set : matrix_content {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ value_group_of_family O.1 (fun i => (a i : dual_algebraic_closure_Q)) ≤ O.v ((j β : dual_algebraic_closure_Q) ^ r) *
      value_group_of_family O.1 fun i => (b i : dual_algebraic_closure_Q)} = ENNReal.ofReal (K.wt f'.toFinset) := by
    rw [← measure_of_finite_places_set]
    congr 2 with O
    rw [f'.mem_toFinset]
    refine not_congr (exists_congr fun β => and_congr (forall_congr' fun i => (un O _).symm) ?_)
    rw [dom]; simp
  have m := height_inequality_with_finite_sets ha hb j u h0 _ hc r M N hN (fun v => by
      obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := dual_algebraic_closure_Q) v
      simpa using hi v)
    (fun w => by
      obtain ⟨O, rfl⟩ := K.finite_place_map_surjective w
      exact (hf O).imp fun β h => (K.valuation_inequality_equivalence_reduction_valuation_roth O a b N (j β ^ r)).2 (by simpa using h))
    W f'.toFinset hW fun w h => not_not.1 fun e => h (f'.mem_toFinset.2 e)
  rw [h_finset_exists, continuous_val_set, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul M.cast_nonneg,
    ← ENNReal.ofReal_mul r.cast_nonneg, ← ENNReal.ofReal_add (abs_log_height_nonneg _) (mul_nonneg M.cast_nonneg (weight_nonneg_weighted_summability_and_module_lift _))]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [norm_compatible_with_embedding, norm_compatible_with_embedding, number_field_data.wt, number_field_data.wt]
  refine le_of_mul_le_mul_right ?_ d0
  field_simp
  linarith
end

end
end reduction_valuation_roth
