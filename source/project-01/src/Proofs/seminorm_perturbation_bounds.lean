module

public import Proofs.convolution_scaling_limits

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : norm_structure_indexed_norm_entropy_fiber C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem sum_bound_over_coproduct (b : R) (a : μ ⊕ ι → C) :
    r.ones_matrix (fun _ : Unit => b) a ≤ r.ones_matrix (fun _ : Unit => b) (a ∘ .inl) + r.ones_matrix (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem seminorm_injective_reindexing_bound (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.ones_matrix (fun _ : Unit => b) a + ∑ m, r.one_2 b (a (e m)) ≤
      r.ones_matrix (fun _ : Unit => b) (a ∘ e) + ∑ i, r.one_2 b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.ones_matrix (fun _ : Unit => b) (a ∘ E) = r.ones_matrix (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.sum_option_equiv (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := sum_bound_over_coproduct r b (a ∘ E)
  have h3 := r.norm_finite_matrix_bound (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.one_2 b (a i) = ∑ m, r.one_2 b (a (e m)) + ∑ i, r.one_2 b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold norm_structure_indexed_norm_entropy_fiber.ones_matrix at h2 ⊢
  linarith
end rank

theorem seminorm_exp_scaling {C R : Type} {r : finite_gen_and_algebraic_trivial C R} (hr : r.good_shift_structure) (b : Tag R) (c : C) (h : ℝ) :
    r.one_2 b ⟨c, h⟩ = Real.exp h * r.one_2 b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, norm_structure_indexed_norm_entropy_fiber.one_2] using key

def iterated_perturbation_config {A : Type} [Fintype A] (l : ℝ) (c : weighted_family A) (n : ℕ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action l (fun _ : Unit => weighted_family.Sub_prod fun _ : Fin (n + 1) => weighted_family.delta_family A)
    (fun i : Fin (n + 1) => weighted_family.Sub_prod fun p => if p = i then weighted_family.delta_family A else c) fun _ _ => 1

def bool_perturbation_config {A : Type} [Fintype A] (l : ℝ) (c : weighted_family A) (β : ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action l (fun _ : Unit => weighted_family.delta_family A) (fun o : Bool => if o then c.up β else weighted_family.delta_family A) fun _ _ => 1

def curry_at_pair {A P : Type} [Fintype A] [Fintype P] (c : weighted_family A) (f : P → Bool) : weighted_family (P → A) :=
  weighted_family.Sub_prod fun p => if f p then c else weighted_family.delta_family A

theorem selective_config_up_scaling {A P : Type} [Fintype A] [Fintype P] (c : weighted_family A) (f : P → Bool) (l β : ℝ) :
    (curry_at_pair c f).up (l * ∑ p, if f p then β else 0) =
      weighted_family.Sub_prod fun p => if f p then c.up (l * β) else weighted_family.delta_family A := by
  rw [curry_at_pair, mul_sum, ← product_up_sum_decomposition]
  congr 1
  funext p
  cases f p <;> simp [scale_zero_id]

theorem selective_config_norm_bound {A P : Type} [Fintype A] [Fintype P] (c : weighted_family A) (f : P → Bool) :
    (curry_at_pair c f).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ Fintype.card P * c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := by
  refine (weighted_family.pi_type_norm_le_sum _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [trivial_entropy_is_zero] using c.norm_nonneg_tensor_product_filtration
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, weighted_family (𝒜 σ)}

theorem selective_config_limit_product {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (computable_pair_computable_function_closure_5_2 l (weighted_family.delta_family _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (computable_pair_computable_function_closure_5_2 l (weighted_family.Sub_prod fun _ : ι => weighted_family.delta_family (𝒜 σ)) (curry_at_pair (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [curry_at_pair, ex_pi_product_decomposition]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (ex_of_scaled_pair_eq_one F hl.le l).symm)
  · exact hP

theorem iterated_config_limit_bound (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (computable_pair_computable_function_closure_5_2 l (weighted_family.delta_family _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (bool_perturbation_config l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (iterated_perturbation_config l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have fiber_sign_card_bound := selective_config_limit_product F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_2 F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => curry_at_pair (c σ) f)
    (fun (_ : Unit) σ => weighted_family.Sub_prod fun _ : Fin (n + 1) => weighted_family.delta_family (𝒜 σ))
    (fun f => squeeze_zero (fun _ => weighted_family.norm_nonneg_tensor_product_filtration _) (fun σ => selective_config_norm_bound _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => weighted_family.norm_nonneg_tensor_product_filtration _) (fun σ => weighted_family.pi_type_norm_le_sum _) (by simp [trivial_entropy_is_zero]))
    fun f _ => ⟨_, (fiber_sign_card_bound f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have house_one_le_one_house_function_and_theta_polynomials (f) : r.one_2 ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [seminorm_exp_scaling hshift, tendsto_nhds_unique (hr.one_2 F f ()) (fiber_sign_card_bound f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have cubic_diophantine_bound_for_helper_fn : ∑ f, r.one_2 ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [house_one_le_one_house_function_and_theta_polynomials]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.one_2 ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.one_2 ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [house_one_le_one_house_function_and_theta_polynomials, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have h_det_norm_lower_bound : T ^ (n + 1) ≤ r.ones_matrix (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := ex_card_power_inequality F (P := Fin (n + 1)) l hl (weighted_family.delta_family (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else weighted_family.delta_family _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, scale_zero_id, a, selective_config_up_scaling, bool_perturbation_config] using h
  refine ⟨r.ones_matrix (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [scale_zero_id, iterated_perturbation_config, curry_at_pair, e]
  · have homogeneous_poly_norm_bound_variety_ideal_tools : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := seminorm_injective_reindexing_bound r ⟨(), 0⟩ a he
    rw [cubic_diophantine_bound_for_helper_fn, hsome, homogeneous_poly_norm_bound_variety_ideal_tools] at split
    rw [Real.exp_nat_mul] at hcol
    unfold norm_structure_indexed_norm_entropy_fiber.ones_matrix at split h_det_norm_lower_bound ⊢
    linarith

theorem algebraic_lower_bound_for_N {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have h_log_height_nonneg_2 : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one h_log_height_nonneg_2).2 hn
  have u_q_eq_n_plus_one : u * Q = n + 1 := div_mul_cancel₀ _ h_log_height_nonneg_2.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) h_log_height_nonneg_2.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← u_q_eq_n_plus_one]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have house_pow_le_pow_house : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
