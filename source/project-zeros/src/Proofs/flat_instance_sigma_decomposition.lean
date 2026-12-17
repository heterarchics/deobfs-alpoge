module

public import Proofs.conditional_assignment_entropy
public import Proofs.schwarz_lemma_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable (F : Flat) {a b : flat_instance_indexed_norm_entropy_fiber}

theorem flat_mean_sup_projection_equals_g {V : Type} [Fintype V] [DecidableEq V] (y : V → euclidean_plane) : F.g y = eval_subst_valuation y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain rfl : y = fun _ => 0 := funext hV.elim
    rw [constant_zero_indexed_norm_entropy_fiber, valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hV.elim u, zero_div]
  · exact F.flat_mean_sup_projection_equals_g y

theorem empty_type_mul_eq_base (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.flat_energy F = a.kronecker_delta_index := by
  have hw : a.wt = 0 := funext hV.elim
  rw [flat_energy, hw, height_function_structure_indexed_norm_entropy_fiber.complexity_zero_weight_eq_val _ ha]
  simp [entropy_structure_instance, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hV.elim u]

theorem mul_T_nonzero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem mul_entropy_additive (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).flat_energy F = a.flat_energy F + b.flat_energy F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  have e := le_antisymm
    (height_function_structure_indexed_norm_entropy_fiber.entropy_le_of_pointwise_function_domination (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (a.mul b).y) (T := of_product (push Sum.inl a.T) (push Sum.inr b.T))
      (Sum.rec (motive := fun v => (a.mul b).X v → _) (fun v z => (Function.update x v z, x'))
        fun v z => (x, Function.update x' v z))
      (fun z => by
        simp only [of_product, push, flat_instance_indexed_norm_entropy_fiber.mul]
        congr 1 <;> congr 1 <;> funext v
        exacts [(Function.update_self (β := a.X) v (z (.inl v)) x).symm,
          (Function.update_self (β := b.X) v (z (.inr v)) x').symm])
      (mul_T_nonzero ha hb) (ws := (a.mul b).wt) fun v z => by
        cases v with
        | inl v => simpa [flat_instance_indexed_norm_entropy_fiber.mul, filter_eq'] using
            (congrArg (a.wt v) (Function.update_self v z x)).ge
        | inr v => simpa [flat_instance_indexed_norm_entropy_fiber.mul, filter_eq'] using
            (congrArg (b.wt v) (Function.update_self v z x')).ge)
    (height_function_structure_indexed_norm_entropy_fiber.entropy_le_of_pointwise_function_domination (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (a.mul b).y) (T := (a.mul b).T)
      (Sum.rec (motive := fun v => _ → (a.mul b).X v) (fun v p => p.1 v) fun v p => p.2 v)
      (fun _ => rfl) (Function.ne_iff.2 ⟨fun _ => (x, x'), _root_.mul_ne_zero hx hx'⟩)
      (ws := fun (v : a.V ⊕ b.V) p => (∑ u with Sum.inl u = v, a.wt u (p.1 u)) +
        ∑ u with Sum.inr u = v, b.wt u (p.2 u))
      fun v z => by cases v <;> simp [flat_instance_indexed_norm_entropy_fiber.mul, filter_eq'])
  have k := entropy_additivity_indexed_norm_entropy_fiber F.tovaluation_class_entropy_decomposition_determinant_3 (a.mul b).y (S := push Sum.inl a.T)
    (T := push Sum.inr b.T) (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x, hx⟩)
    (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x', hx'⟩)
    (fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inl u = v, a.wt u (q u))
    fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inr u = v, b.wt u (q u)
  beta_reduce at k
  have := (e.trans k).trans (congrArg₂ (· + ·) (entropy_pushforward F.tovaluation_class_entropy_decomposition_determinant_3 Sum.inl ha (a.mul b).y a.wt)
    (entropy_pushforward F.tovaluation_class_entropy_decomposition_determinant_3 Sum.inr hb (a.mul b).y b.wt))
  change _ = (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 a.y).sup_valuation_ratio a.T a.wt + (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 b.y).sup_valuation_ratio b.T b.wt at this
  have h0 : (a.mul b).kronecker_delta_index = a.kronecker_delta_index + b.kronecker_delta_index := rfl
  rw [flat_energy, flat_energy, flat_energy]
  linarith

open Classical in
@[reducible] def iInf_mem_x {M : Type} [Fintype M] (Y : M → flat_instance_indexed_norm_entropy_fiber) : flat_instance_indexed_norm_entropy_fiber where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  kronecker_delta_index := ∑ m, (Y m).kronecker_delta_index

theorem sigma_type_weight_decomposition {M : Type} [Fintype M] (Y : M → flat_instance_indexed_norm_entropy_fiber) (z : ∀ p, (iInf_mem_x Y).X p) :
    (iInf_mem_x Y).step_integral z = ∑ m, (Y m).step_integral fun l => z ⟨m, l⟩ := by
  simp [step_integral, Fintype.sum_sigma, sum_add_distrib]

theorem sigma_T_nonzero {M : Type} [Fintype M] {Y : M → flat_instance_indexed_norm_entropy_fiber} (h : ∀ m, (Y m).T ≠ 0) :
    (iInf_mem_x Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem sigma_equiv_reindex_flat_instance_fiber_sigma_3 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → flat_instance_indexed_norm_entropy_fiber) :
    (iInf_mem_x Y).field_lifting_and_implicit_function (iInf_mem_x fun m => Y (e m)) := by
  refine field_lifting_and_implicit_function.of_finite_fibers_x (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
    (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => ?_
  rw [sigma_type_weight_decomposition, sigma_type_weight_decomposition]
  exact (e.sum_comp fun m => (Y m).step_integral fun l => z ⟨m, l⟩).ge

private def option_mul_V_equiv {M : Type} [Fintype M] (Y : Option M → flat_instance_indexed_norm_entropy_fiber) :
    (iInf_mem_x Y).V → ((Y none).mul (iInf_mem_x fun m => Y (some m))).V
  | ⟨none, l⟩ => .inl l
  | ⟨some m, l⟩ => .inr ⟨m, l⟩

private def option_mul_X_inclusion {M : Type} [Fintype M] (Y : Option M → flat_instance_indexed_norm_entropy_fiber) :
    ∀ p, ((Y none).mul (iInf_mem_x fun m => Y (some m))).X (option_mul_V_equiv Y p) → (iInf_mem_x Y).X p
  | ⟨none, _⟩, x => x
  | ⟨some _, _⟩, x => x

theorem option_sigma_eq {M : Type} [Fintype M] (Y : Option M → flat_instance_indexed_norm_entropy_fiber) (h : ∀ m, (Y m).T ≠ 0) :
    (iInf_mem_x Y).flat_energy F = ((Y none).mul (iInf_mem_x fun m => Y (some m))).flat_energy F := by
  refine le_antisymm (field_lifting_and_implicit_function.dominates_entropy_le F ?_ (sigma_T_nonzero h))
    (field_lifting_and_implicit_function.dominates_entropy_le F ?_ (mul_T_nonzero (h none) (sigma_T_nonzero fun m => h (some m))))
  · refine field_lifting_and_implicit_function.of_finite_fibers_x (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (fun v => by cases v <;> rfl) (fun _ _ => True)
      (Sum.rec (motive := fun v => (iInf_mem_x Y).X (Sum.elim (fun l => ⟨none, l⟩)
        (fun p => ⟨some p.1, p.2⟩) v) → ((Y none).mul (iInf_mem_x fun m => Y (some m))).X v)
        (fun _ => id) fun _ => id)
      (fun z _ => Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => by
      rw [mul_eval_add, sigma_type_weight_decomposition, Fintype.sum_option]
      exact add_le_add le_rfl (sigma_type_weight_decomposition (fun m => Y (some m)) fun p => z ⟨some p.1, p.2⟩).ge
  · refine field_lifting_and_implicit_function.of_finite_fibers_x (option_mul_V_equiv Y) (fun p => by rcases p with ⟨_ | m, l⟩ <;> rfl)
      (fun _ _ => True) (option_mul_X_inclusion Y) (fun z _ => (Fintype.prod_option fun o =>
        (Y o).T fun l => option_mul_X_inclusion Y ⟨o, l⟩ (z (option_mul_V_equiv Y ⟨o, l⟩))).symm)
      (fun _ _ _ => trivial) fun z _ => by
      rw [mul_eval_add, sigma_type_weight_decomposition Y, Fintype.sum_option]
      exact add_le_add le_rfl (sigma_type_weight_decomposition _ _).le

theorem sigma_sum_x {M : Type} [Fintype M] (Y : M → flat_instance_indexed_norm_entropy_fiber) (h : ∀ m, (Y m).T ≠ 0) :
    (iInf_mem_x Y).flat_energy F = ∑ m, (Y m).flat_energy F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → flat_instance_indexed_norm_entropy_fiber, (∀ m, (Y m).T ≠ 0) → (iInf_mem_x Y).flat_energy F = ∑ m, (Y m).flat_energy F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := field_lifting_and_implicit_function.dominates_entropy_le F (sigma_equiv_reindex_flat_instance_fiber_sigma_3 e Y) (sigma_T_nonzero h)
    have h2 := field_lifting_and_implicit_function.dominates_entropy_le F (sigma_equiv_reindex_flat_instance_fiber_sigma_3 e.symm fun m => Y (e m)) (sigma_T_nonzero fun _ => h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ => h _]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro Y h
    rw [empty_type_mul_eq_base (a := iInf_mem_x Y) F ⟨fun p => p.1.elim⟩ (sigma_T_nonzero h)]
    simp
  · intro α _ ih Y h
    rw [option_sigma_eq F Y h, mul_entropy_additive F (h none) (sigma_T_nonzero fun _ => h _), ih _ fun _ => h _,
      Fintype.sum_option]

@[reducible] def pow (a : flat_instance_indexed_norm_entropy_fiber) (n : ℕ) : flat_instance_indexed_norm_entropy_fiber where
  V := a.V
  X v := Fin n → a.X v
  T := power_2 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  kronecker_delta_index := n * a.kronecker_delta_index

theorem pow_linear (ha : a.T ≠ 0) (n : ℕ) : (pow a n).flat_energy F = n * a.flat_energy F := by
  simp only [flat_energy, pow, height_function_structure_indexed_norm_entropy_fiber.entropy_nfold_product _ ha]
  ring

theorem pow_decomposition (a : flat_instance_indexed_norm_entropy_fiber) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).step_integral z = ∑ i, a.step_integral fun v => z v i := by
  simp only [step_integral, pow, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

open Classical in
@[reducible] def approximation_step_frobenius_approximation_convergence (a : flat_instance_indexed_norm_entropy_fiber) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    flat_instance_indexed_norm_entropy_fiber :=
  { pow a n with T := fun z => if min_as_double_indicator_sum c (z u) = k then power_2 n a.T z else 0 }

theorem entropy_bound_via_truncated_power (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (approximation_step_frobenius_approximation_convergence a u c n k).T ≠ 0 → (approximation_step_frobenius_approximation_convergence a u c n k).flat_energy F ≤ n * s) : a.flat_energy F ≤ s := by
  rw [flat_energy, ← le_sub_iff_add_le]
  refine height_function_structure_indexed_norm_entropy_fiber.invariant_le_s_of_bound _ ha fun n τ hP => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hP
  have hτ := nonzero_weighted_count_implies_fiber_match hz₀
  have hk : ∀ z : ∀ v, Fin n → a.X v, (∀ v, min_as_double_indicator_sum (fun x => x) (z v) = τ v) →
      min_as_double_indicator_sum c (z u) = min_as_double_indicator_sum c (z₀ u) :=
    fun z hz => fiber_count_congruence c ((hz u).trans (hτ u).symm)
  generalize min_as_double_indicator_sum c (z₀ u) = k at hk
  have key := height_function_structure_indexed_norm_entropy_fiber.val_bound_via_family (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 a.y) (T := (approximation_step_frobenius_approximation_convergence a u c n k).T) (n := 1)
    (wt := (approximation_step_frobenius_approximation_convergence a u c n k).wt) (w := weighted_sum_indexed_norm_entropy_fiber a.wt τ) (fun _ x _ => x)
    (fun v x => min_as_double_indicator_sum (fun x => x) x = τ v)
    (fun z hz => (weighted_count_matches_when_fiber_equals_type _ _ hz).trans ((ite_eq_left (hk z hz)).symm.trans
      (Fin.prod_univ_one fun _ => (approximation_step_frobenius_approximation_convergence a u c n k).T z).symm))
    (fun _ => weighted_count_vanishes_on_fiber_mismatch _ _) (fun z hz => by rw [weighted_sum_expansion_indexed_norm_entropy_fiber a.wt hz]; simp) hP
  have hL : (approximation_step_frobenius_approximation_convergence a u c n k).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, by simpa [approximation_step_frobenius_approximation_convergence, hk z₀ hτ, weighted_count_matches_when_fiber_equals_type _ _ hτ] using hz₀⟩
  have h0 : (approximation_step_frobenius_approximation_convergence a u c n k).flat_energy F = (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 a.y).sup_valuation_ratio (approximation_step_frobenius_approximation_convergence a u c n k).T (approximation_step_frobenius_approximation_convergence a u c n k).wt +
    n * a.kronecker_delta_index := rfl
  rw [Nat.cast_one, one_mul] at key
  change (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 a.y).val (color_indicator (fun _ x => x) a.T n τ) + _ ≤ _ at key
  linarith [h n k hL]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
