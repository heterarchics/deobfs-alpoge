module

public import Proofs.entropy_transfer_inequality
public import Proofs.height_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable (F : Flat) {a b : flat_instance_indexed_norm_entropy_fiber}

theorem f_g_eq {V : Type} [Fintype V] [DecidableEq V] (y : V → euclidean_plane) : F.g y = eval_subst_valuation y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hV.elim u, zero_div, ← length_constant_map_zero (V := V) 0]
    exact congrArg eval_subst_valuation (Subsingleton.elim ..)
  · exact F.f_g_eq y

theorem eq_empty_V (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.flat_energy F = a.kronecker_delta_index := by
  rw [flat_energy, show a.wt = 0 from Subsingleton.elim .., valuation_structure_indexed_norm_entropy_fiber.entropy_zero_weight_equals_val _ ha, entropy_val_simp,
    F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hV.elim u, zero_add]

theorem mul_T_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem weight_mul_additive (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).flat_energy F = a.flat_energy F + b.flat_energy F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → euclidean_plane := Sum.elim a.y b.y
  have h1 := entropy_additivity_indexed_norm_entropy_fiber F.tovaluation_class_entropy_decomposition_determinant_2 y (push_nonzero ha Sum.inl) (push_nonzero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [entropy_pushforward _ _ ha, entropy_pushforward _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).mul_fintype
  have h2 : (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 a.y).sup_valuation_ratio a.T a.wt + (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 b.y).sup_valuation_ratio b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).entropy_transfer_via_map (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (mul_T_ne_zero ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).entropy_transfer_via_map (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (mul_ne_zero_2 (push_nonzero ha _) (push_nonzero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.kronecker_delta_index + b.kronecker_delta_index) = _
  rw [h2, flat_energy, flat_energy]
  ring

open Classical in
@[reducible] def Sub_prod {M : Type} [Fintype M] (Y : M → flat_instance_indexed_norm_entropy_fiber) : flat_instance_indexed_norm_entropy_fiber where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  kronecker_delta_index := ∑ m, (Y m).kronecker_delta_index

theorem pi_expectation {M : Type} [Fintype M] (Y : M → flat_instance_indexed_norm_entropy_fiber) (z : ∀ p, (Sub_prod Y).X p) :
    (Sub_prod Y).step_integral z = ∑ m, (Y m).step_integral fun l => z ⟨m, l⟩ := by
  have : (Sub_prod Y).step_integral z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).kronecker_delta_index := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem sigma_nonzero_of_all_nonzero {M : Type} [Fintype M] {Y : M → flat_instance_indexed_norm_entropy_fiber} (h : ∀ m, (Y m).T ≠ 0) : (Sub_prod Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem sigma_equiv_reindex_flat_instance_fiber_sigma_2 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → flat_instance_indexed_norm_entropy_fiber) :
    (Sub_prod Y).field_lifting_and_implicit_function (Sub_prod fun m => Y (e m)) :=
  field_lifting_and_implicit_function.via_predicate_support (a := Sub_prod Y) (b := Sub_prod fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [pi_expectation, pi_expectation]
      exact (e.sum_comp fun m => (Y m).step_integral fun l => z ⟨m, l⟩).ge

theorem sigma_empty_sum {M : Type} [Fintype M] [IsEmpty M] (Y : M → flat_instance_indexed_norm_entropy_fiber) (h : ∀ m, (Y m).T ≠ 0) :
    (Sub_prod Y).flat_energy F = ∑ m, (Y m).flat_energy F := by
  rw [eq_empty_V F (a := Sub_prod Y) ⟨fun p => isEmptyElim p.1⟩ (sigma_nonzero_of_all_nonzero h)]
  simp

theorem sigma_option_decomposition {M : Type} [Fintype M] (Y : Option M → flat_instance_indexed_norm_entropy_fiber) (h : ∀ m, (Y m).T ≠ 0) :
    (Sub_prod Y).flat_energy F = ((Y none).mul (Sub_prod fun m => Y (some m))).flat_energy F := by
  refine le_antisymm (field_lifting_and_implicit_function.counting_at_N_bound F ?_ (sigma_nonzero_of_all_nonzero h)) (field_lifting_and_implicit_function.counting_at_N_bound F ?_ (mul_T_ne_zero (h _) (sigma_nonzero_of_all_nonzero fun _ => h _)))
  · refine field_lifting_and_implicit_function.via_predicate_support (a := Sub_prod Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((pi_expectation Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (mul_expectation ..).trans (congrArg _ (pi_expectation ..))).le
  · refine field_lifting_and_implicit_function.via_predicate_support (b := Sub_prod Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((pi_expectation ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (mul_expectation ..).trans (congrArg _ (pi_expectation ..))).ge

theorem sigma_weighted_count_sum {M : Type} [Fintype M] (Y : M → flat_instance_indexed_norm_entropy_fiber) (h : ∀ m, (Y m).T ≠ 0) : (Sub_prod Y).flat_energy F = ∑ m, (Y m).flat_energy F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → flat_instance_indexed_norm_entropy_fiber, (∀ m, (Y m).T ≠ 0) → (Sub_prod Y).flat_energy F = ∑ m, (Y m).flat_energy F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (field_lifting_and_implicit_function.counting_at_N_bound F (sigma_equiv_reindex_flat_instance_fiber_sigma_2 e Y) (sigma_nonzero_of_all_nonzero h)) ?_
    have := field_lifting_and_implicit_function.counting_at_N_bound F (sigma_equiv_reindex_flat_instance_fiber_sigma_2 e.symm fun m => Y (e m)) (sigma_nonzero_of_all_nonzero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact sigma_empty_sum F Y h
  · rw [sigma_option_decomposition F Y h, weight_mul_additive F (h _) (sigma_nonzero_of_all_nonzero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : flat_instance_indexed_norm_entropy_fiber) (n : ℕ) : flat_instance_indexed_norm_entropy_fiber where
  V := a.V
  X v := Fin n → a.X v
  T := power_2 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  kronecker_delta_index := n * a.kronecker_delta_index

theorem pow_weighted_count_linear (ha : a.T ≠ 0) (n : ℕ) : (pow a n).flat_energy F = n * a.flat_energy F := by
  rw [flat_energy, flat_energy, mul_add, ← valuation_structure_indexed_norm_entropy_fiber.entropy_power_scaling _ ha]

theorem pow_fiberwise_sum (a : flat_instance_indexed_norm_entropy_fiber) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).step_integral z = ∑ i, a.step_integral fun v => z v i := by
  have : (pow a n).step_integral z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.kronecker_delta_index := rfl
  rw [this, sum_comm]
  simp [step_integral, sum_add_distrib]

open Classical in
@[reducible] def approximation_step_frobenius_approximation_convergence (a : flat_instance_indexed_norm_entropy_fiber) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : flat_instance_indexed_norm_entropy_fiber :=
  { pow a n with T := fun z => if complexity_card_filter c (z u) = k then power_2 n a.T z else 0 }

theorem bound_via_filtered_power (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (approximation_step_frobenius_approximation_convergence a u c n k).T ≠ 0 → (approximation_step_frobenius_approximation_convergence a u c n k).flat_energy F ≤ n * s) : a.flat_energy F ≤ s := by
  classical
  rw [flat_energy, ← le_sub_iff_add_le]
  refine valuation_structure_indexed_norm_entropy_fiber.optimal_height_leq_s _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, complexity_card_filter (fun a => a) (z v) = τ v) :
      color_indicator (fun _ a => a) a.T n τ z = (approximation_step_frobenius_approximation_convergence a u c n (complexity_card_filter c (z₀ u))).T z :=
    (weighted_count_matches_when_type_matches _ _ hz).trans
      (ite_eq_left (fiber_count_congr_of_index_fibers c ((hz u).trans (weighted_count_nonzero_implies_type_match hz₀ u).symm))).symm
  have h0 : (approximation_step_frobenius_approximation_convergence a u c n (complexity_card_filter c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (weighted_count_nonzero_implies_type_match hz₀) ▸ hz₀⟩
  have h1 := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 a.y).valuation_bound_via_indexed_family (n := 1) (T := (approximation_step_frobenius_approximation_convergence a u c n (complexity_card_filter c (z₀ u))).T)
    (wt := (pow a n).wt) (w := weighted_type_sum a.wt τ) (fun _ x _ => x) (fun v x => complexity_card_filter (fun a => a) x = τ v)
    (fun z hz => by simp [power_2, hT z hz]) (fun _ => weighted_count_zero_when_type_mismatch _ _)
    (fun z hz => by simp [weighted_sum_decomposition_indexed_norm_entropy_fiber a.wt hz]) hp
  have h2 : (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 a.y).sup_valuation_ratio (approximation_step_frobenius_approximation_convergence a u c n (complexity_card_filter c (z₀ u))).T (pow a n).wt + n * a.kronecker_delta_index ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
