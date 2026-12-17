import Proofs.tensor_differential_submodule

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open NumberField Height KaehlerDifferential

variable {F : Type} [Field F] [NumberField F] {C : smooth_proper_integral_curve F}

def bounded_height_condition_field_extension_valuation (x : C.pointed_stalk_hom) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (t : C.field) (s : Fin n → C.field)
  (a : Fin n → F) (c : InfinitePlace F → Fˣ) (c' : FinitePlace F → Fˣ), ideal_scaling_condition x t → a ≠ 0 →
  (∀ i, s i • omega_tprod F m (D F _ t) ∈ C.submodule_infimum_outside_set T m ∧ integral_element_at_point x.sequence_term (s i - algebraMap F _ (a i))) →
  (∀ i σ, C.top_val σ m ((c (InfinitePlace.mk σ) : F) • s i) t ≤ 1) →
  (∀ i v, valuation_subring_condition_field_extension_valuation (((c' v : F) • s i) • omega_tprod F m (D F _ t)) v.1) → {v : FinitePlace F | v (c' v) ≠ 1}.Finite →
    logHeight a + (∑ v : InfinitePlace F, v.mult * Real.log (v (c v)) + ∑ᶠ v : FinitePlace F, Real.log (v (c' v))) ≤ h

omit [NumberField F] in
open CategoryTheory in
theorem integral_element_at_point.smul {y : C.X} {f : C.field} (h : integral_element_at_point y f) (c : F) : integral_element_at_point y (c • f) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom c * t,
    Ideal.mul_mem_left _ _ ht, ?_⟩
  rw [map_mul, Algebra.smul_def]
  exact congrArg (· * _) (C.X.presheaf.germ_stalkSpecializes_apply _ _ _)

theorem height_bound_inequality_field_extension_valuation.scaled_approximating_set {x : C.pointed_stalk_hom} {T : Set C.X} {m : ℕ} {h : ℝ} (H : height_bound_inequality_field_extension_valuation x T m h) :
    bounded_height_condition_field_extension_valuation x T m h := by
  intro n t s a c c' ht ha hp hm hi hb
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ha
  have : Nonempty (Fin n) := ⟨i₀⟩
  have key : ∀ v : AbsoluteValue F ℝ, ∃ i, a i ≠ 0 ∧ ⨆ i, v (a i) = v (a i) := fun v => by
    obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v (a i))
    exact ⟨i, v.pos_iff.1 ((v.pos h₀).trans_le (e ▸ Finite.le_ciSup (fun i => v (a i)) i₀)), e.symm⟩
  choose i ne sup using key
  have smul (u : Fˣ) (v) : periodic_function_structure x T m t ((u : F) • s (i v)) (u * a (i v)) :=
    ⟨smul_assoc (u : F) (s (i v)) (omega_tprod F m (D F _ t)) ▸ Submodule.smul_mem _ _ (hp _).1,
      by simpa [smul_sub, Algebra.smul_def, mul_sub] using (hp (i v)).2.smul u, mul_ne_zero u.ne_zero (ne v)⟩
  have hf : {v : FinitePlace F | v (a (i v.1)) ≠ 1}.Finite :=
    (Set.finite_iUnion fun j : {j // a j ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset
      fun v frame_derivative_formula => Set.mem_iUnion.2 ⟨⟨_, ne _⟩, frame_derivative_formula⟩
  have neg_log : ∀ {f : FinitePlace F → ℝ}, {v | f v ≠ 1}.Finite → (fun v => Real.log (f v)).HasFiniteSupport :=
    fun hf => hf.subset fun v frame_derivative_formula e => frame_derivative_formula (by simp [e])
  have inner_product_form : ∀ (v : InfinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  have partial_sum_mul_element : ∀ (v : FinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  refine le_of_eq_of_le ?_ (H t _ _ _ _ ht (fun v => ⟨smul (c v) v.1, fun σ e => e ▸ hm _ σ⟩)
    (fun v => ⟨smul (c' v) v.1, hi _ v⟩) ((hf.union hb).subset fun v frame_derivative_formula => by by_contra e; simp_all))
  have e₁ : ∀ v : InfinitePlace F, ⨆ i, v (a i) = v (a (i v.1)) := fun v => sup v.1
  have e₂ : ∀ v : FinitePlace F, ⨆ i, v (a i) = v (a (i v.1)) := fun v => sup v.1
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq ha]
  simp only [e₁, e₂, map_mul]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (inner_product_form v (ne _)) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => partial_sum_mul_element v (ne _)).ne',
    Real.log_prod fun v _ => (pow_pos (inner_product_form v (ne _)) _).ne', Real.log_finprod fun v => partial_sum_mul_element v (ne _)]
  simp only [fun v => Real.log_mul (inner_product_form v (c v).ne_zero).ne' (inner_product_form v (ne v.1)).ne',
    fun v => Real.log_mul (partial_sum_mul_element v (c' v).ne_zero).ne' (partial_sum_mul_element v (ne v.1)).ne', Real.log_pow, mul_add, Finset.sum_add_distrib]
  rw [finsum_add_distrib (neg_log hb) (neg_log hf)]
  ring

end bounded_height_framework.smooth_proper_integral_curve
