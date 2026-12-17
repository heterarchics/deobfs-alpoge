module

public import Proofs.scaling_shift_convolution

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) {ι μ : Type} [Fintype ι]
  [Fintype μ]

theorem rank_subadditivity_sum (b : R) (a : μ ⊕ ι → C) :
    r.ones_matrix (fun _ : Unit => b) a ≤
      r.ones_matrix (fun _ : Unit => b) (a ∘ .inl) + r.ones_matrix (fun _ : Unit => b) (a ∘ .inr) := by
  have hb := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr)
    (fun _ _ => 1) (fun _ _ => 1) 0).1
  have hr := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b)
    (Sum.elim (a ∘ .inl) (a ∘ .inr)) (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1)
    (Matrix.of fun _ _ => 1) (by rintro _ (_ | _) _ <;> exact le_rfl)
  have hm : (Matrix.of fun _ _ => 1 : Matrix Unit (Unit ⊕ Unit) ℚ) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) =
      fun (_ : Unit) (_ : μ ⊕ ι) => (1 : ℚ) := by
    ext _ (_ | _) <;> simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [hm, hb, Sum.elim_comp_inl_inr] at hr
  unfold matrix_norm_structure_indexed_norm_entropy_fiber.ones_matrix
  exact_mod_cast hr

theorem rank_injective_embedding_inequality (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.ones_matrix (fun _ : Unit => b) a + ∑ m, r.one_2 b (a (e m)) ≤
      r.ones_matrix (fun _ : Unit => b) (a ∘ e) + ∑ i, r.one_2 b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : r.ones_matrix (fun _ : Unit => b) a = r.ones_matrix (fun _ : Unit => b) (a ∘ E) :=
    congrArg NNReal.toReal (r.indep_family_reindex (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _)).symm
  have hl (m : μ) : E (.inl m) = e m := by simp [E]
  have h1 := rank_subadditivity_sum r b (a ∘ E)
  have h2 := r.norm_total_sum_bound (fun _ : Unit => b) (a ∘ E ∘ Sum.inr) fun _ _ => 1
  have h3 : ∑ i, r.one_2 b (a i) = ∑ m, r.one_2 b (a (e m)) + ∑ j, r.one_2 b (a (E (.inr j))) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]; simp [E]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  unfold matrix_norm_structure_indexed_norm_entropy_fiber.ones_matrix at *
  rw [hE]
  simp only [Function.comp_def, hl] at h1 h2 ⊢
  linarith
end rank

theorem rank_scaled_by_exp {C R : Type} {r : finite_generation_bound C R} (hr : r.good_shift_structure) (b : Tag R) (c : C) (h : ℝ) :
    r.one_2 b ⟨c, h⟩ = Real.exp h * r.one_2 b ⟨c, 0⟩ := by
  have := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [matrix_norm_structure_indexed_norm_entropy_fiber.one_2, Function.comp_def, Tag.up] using this

def iterated_perturbation_config {A : Type} [Fintype A] (l : ℝ) (c : weighted_family A) (n : ℕ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action l (fun _ : Unit => weighted_family.iInf_mem_x fun _ : Fin (n + 1) => weighted_family.pair_bounded A)
    (fun i : Fin (n + 1) => weighted_family.iInf_mem_x fun p => if p = i then weighted_family.pair_bounded A else c) fun _ _ => 1

def boolean_choice_weighted_config {A : Type} [Fintype A] (l : ℝ) (c : weighted_family A) (β : ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action l (fun _ : Unit => weighted_family.pair_bounded A) (fun o : Bool => if o then c.up β else weighted_family.pair_bounded A)
    fun _ _ => 1

def curry_at_pair {A P : Type} [Fintype A] [Fintype P] (c : weighted_family A) (f : P → Bool) : weighted_family (P → A) :=
  weighted_family.iInf_mem_x fun p => if f p then c else weighted_family.pair_bounded A

theorem up_shift_distributes_over_predicate {A P : Type} [Fintype A] [Fintype P] (c : weighted_family A) (f : P → Bool) (l β : ℝ) :
    (curry_at_pair c f).up (l * ∑ p, if f p then β else 0) =
      weighted_family.iInf_mem_x fun p => if f p then c.up (l * β) else weighted_family.pair_bounded A := by
  rw [mul_sum, curry_at_pair, ← product_up_sum_decomposition]
  congr 1; funext p
  cases f p <;> simp [weighted_family.up, weighted_family.pair_bounded]

theorem predicate_weighted_card_bound {A P : Type} [Fintype A] [Fintype P] (c : weighted_family A) (f : P → Bool) :
    (curry_at_pair c f).max_distance ≤ Fintype.card P * c.max_distance := by
  refine (weighted_family.pi_weight_le_sum _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [weighted_family.max_distance, weighted_family.pair_bounded] using c.norm_nonneg_tensor_product_filtration
  · exact le_rfl

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, weighted_family (𝒜 σ)}

theorem tendsto_product_over_finite_index {ι : Type} [Fintype ι] [DecidableEq ι]
    (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hP : Tendsto (fun σ => (pair_height_add l (weighted_family.pair_bounded _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (pair_height_add l (weighted_family.iInf_mem_x fun _ : ι => weighted_family.pair_bounded (𝒜 σ)) (curry_at_pair (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [curry_at_pair, ex_product_decomposition_v2]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · refine tendsto_const_nhds.congr' (hA.mono fun σ h => ?_)
    have := h
    simp [bilinear_form_trivial_expectation F hl.le]
  · simpa using hP

theorem existence_of_limit_with_upper_bound (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).max_distance) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (pair_height_add l (weighted_family.pair_bounded _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (boolean_choice_weighted_config l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (iterated_perturbation_config l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤
        Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hu : vanishing_weight_condition (𝒰 : Filter S) fun (f : Fin (n + 1) → Bool) σ => curry_at_pair (c σ) f := fun f =>
    squeeze_zero (fun _ => weighted_family.norm_nonneg_tensor_product_filtration _) (fun σ => predicate_weighted_card_bound (c σ) f)
      (by simpa using hc.const_mul (Fintype.card (Fin (n + 1)) : ℝ))
  have ht : vanishing_weight_condition (𝒰 : Filter S)
      fun (_ : Unit) σ => weighted_family.iInf_mem_x fun _ : Fin (n + 1) => weighted_family.pair_bounded (𝒜 σ) :=
    fun _ => squeeze_zero (fun _ => weighted_family.norm_nonneg_tensor_product_filtration _)
      (fun _ => (weighted_family.pi_weight_le_sum _).trans (by simp [weighted_family.max_distance, weighted_family.pair_bounded])) tendsto_const_nhds
  obtain ⟨r, hr, hs⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_4 F 𝒰 hl _ _ hu ht fun f _ =>
    ⟨_, (tendsto_product_over_finite_index F 𝒰 hA hl hP f).eventually_le_const (lt_add_one _)⟩
  set Q := Real.exp β * P
  obtain ⟨a, ha⟩ : ∃ a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool),
      ∀ f, a f = ⟨f, ∑ p, if f p then β else 0⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Fin (n + 1) → Bool, ∀ i p, e i p = !decide (p = i) :=
    ⟨_, fun _ _ => rfl⟩
  have house_one_le_one_house_function_and_theta_polynomials (f) : r.one_2 ⟨(), 0⟩ (a f) = ∏ p, if f p then Q else 1 := by
    have h := asymptotic_convergence_condition.one_2 (𝒜 := fun σ => Fin (n + 1) → 𝒜 σ) (r := r)
      (u := fun (f : Fin (n + 1) → Bool) σ => curry_at_pair (c σ) f)
      (t := fun (_ : Unit) σ => weighted_family.iInf_mem_x fun _ : Fin (n + 1) => weighted_family.pair_bounded (𝒜 σ)) F hr f ()
    rw [ha, rank_scaled_by_exp hs, tendsto_nhds_unique h (tendsto_product_over_finite_index F 𝒰 hA hl hP f), Real.exp_sum,
      ← prod_mul_distrib]
    congr 1; funext p; cases f p <;> simp [Q]
  have hcol (i) : r.one_2 ⟨(), 0⟩ (a (e i)) = Q ^ n := by
    rw [house_one_le_one_house_function_and_theta_polynomials, Fin.prod_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
  have cubic_diophantine_bound_for_helper_fn : ∑ f, r.one_2 ⟨(), 0⟩ (a f) = (Q + 1) ^ (n + 1) := by
    simp only [house_one_le_one_house_function_and_theta_polynomials]
    rw [← Fintype.prod_sum fun (_ : Fin (n + 1)) (o : Bool) => if o then Q else 1]
    simp [add_comm]
  have hT' : T ^ (n + 1) ≤ r.ones_matrix (fun _ : Unit => ⟨(), 0⟩) a := by
    have h := hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1
    simp only [ha, mul_zero, neg_zero, scale_zero_id, up_shift_distributes_over_predicate] at h
    refine le_of_tendsto_of_tendsto' (hT.pow (n + 1)) h fun σ => ?_
    have := tensor_ex_unit_power_bound F (P := Fin (n + 1)) l hl (weighted_family.pair_bounded (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else weighted_family.pair_bounded (𝒜 σ)
    rw [Fintype.card_fin] at this
    exact this
  have hN := hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1
  simp only [mul_zero, neg_zero, scale_zero_id] at hN
  refine ⟨r.ones_matrix (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, hN.congr fun σ => ?_, ?_⟩
  · simp only [iterated_perturbation_config, curry_at_pair, he, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  have hshift : r.ones_matrix (fun _ : Unit => ⟨(), 0⟩) (a ∘ e) =
      Real.exp β ^ n * r.ones_matrix (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩ := by
    have hae : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := funext fun i => by
      simp only [Function.comp, ha, Tag.up, zero_add, Tag.mk.injEq, true_and]
      rw [Fin.sum_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
    rw [hae, ← Real.exp_nat_mul]; exact hs.col _ _ _ _
  have exists_integer_valued_element_sharing_kernel := rank_injective_embedding_inequality r ⟨(), 0⟩ a (e := e) fun i j h => by simpa [he] using congrFun h i
  rw [hshift, cubic_diophantine_bound_for_helper_fn] at exists_integer_valued_element_sharing_kernel
  simp only [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at exists_integer_valued_element_sharing_kernel
  push_cast at exists_integer_valued_element_sharing_kernel
  linarith

theorem lower_bound_from_polynomial_inequality {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P)
    (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  have hQ : 0 < E * P := mul_pos hE hP
  set Q := E * P with hq_exists
  set u := ((n : ℝ) + 1) / Q
  have hu : u * Q = n + 1 := div_mul_cancel₀ _ hQ.ne'
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hQ).2 hn
  have diag_conjugator_low_eigenvalue : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    have := pow_add_mul_le_add_pow hQ.le (by linarith) (b := T - Q) (n + 1)
    simpa using this
  have exp_nilpotent_intertiner : (1 + 1 / Q) ^ (n + 1) ≤ Real.exp u := by
    calc (1 + 1 / Q) ^ (n + 1) ≤ Real.exp (1 / Q) ^ (n + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / Q)]
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; push_cast; ring
  have bound_monotone_exponent : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have e : (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
      rw [← mul_pow]; field_simp
    rw [e]; gcongr
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu1)).2]
  have e1 : Q ^ (n + 1) * (1 + u + u ^ 2) =
      Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [pow_succ]; linear_combination (Q ^ n * (1 + u)) * hu
  have e2 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q - u) := by
    rw [hq_exists, mul_pow]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  rw [e2]
  nlinarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
