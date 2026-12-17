module
public import Proofs.modular_form_discriminant_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p} {ψ : mat2_zmod_p p}
variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p}
  {m : mat2_zmod_p p → Fin r → Fin r → cyclotomic_subring p} {R : mat2_zmod_p p → ℍ → ℍ → ℂ}

open Classical in
noncomputable def j_invariant_order (τ : ℍ) : ℕ := if modular_j_invariant_ratio τ = 0 then 3 else if modular_j_invariant_ratio τ = 1728 then 2 else 1

theorem j_invariant_order_well_defined {τ τ' : ℍ} (h : modular_j_invariant_ratio τ = modular_j_invariant_ratio τ') : j_invariant_order τ = j_invariant_order τ' := by
  unfold j_invariant_order; rw [h]

theorem analytic_order_j_difference (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (τ : ℍ) :
    analyticOrderAt (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ) (τ : ℂ) = j_invariant_order τ := by
  rw [hO τ]; unfold j_invariant_order; split_ifs <;> simp

theorem analytic_at_j_difference (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ) (τ : ℂ) := by
  have h := analytic_order_j_difference hO τ
  have kernel_nonzero : analyticOrderAt (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ) (τ : ℂ) ≠ 0 := by
    rw [h]; unfold j_invariant_order; split_ifs <;> simp
  exact (analyticOrderAt_ne_zero.mp kernel_nonzero).1

theorem modular_form_approximation_structure.analytic_at_R_psi (h : modular_form_approximation_structure c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : AnalyticAt ℂ (fun z : ℂ => R ψ τ₁ (ofComplex z)) (τ₂ : ℂ) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h.pos.2.ne'
  have hb : ∀ i, AnalyticAt ℂ (fun z : ℂ => b i (ofComplex z)) (τ₂ : ℂ) := fun i =>
    (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos)
  have key : (fun z : ℂ => R ψ τ₁ (ofComplex z)) = fun z : ℂ =>
      (n : ℂ)⁻¹ * ∑ i, ∑ i', ((m ψ i i' : ℂ) * b i τ₁) * b i' (ofComplex z) := by
    funext z
    rw [← h.tensor ψ τ₁ (ofComplex z) hψ, inv_mul_cancel_left₀ hn]
  rw [key]
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun i' _ => analyticAt_const.mul (hb i'))

theorem analytic_order_product {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderAt (f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have H_product_rule : (fun z => ∏ i ∈ insert a s, f i z) = f a * fun z => ∏ i ∈ s, f i z := by
      funext z; simp [Finset.prod_insert ha]
    rw [H_product_rule, analyticOrderAt_mul (hf a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_prod _ fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem analytic_order_j_mobius_transform (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (τ₁ τ₂ : ℍ) {a b d : ℕ} (ha : 0 < a)
    (hd : 0 < d) :
    AnalyticAt ℂ (fun z : ℂ => modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
        (τ₂ : ℂ) ∧
      analyticOrderAt
          (fun z : ℂ => modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
          (τ₂ : ℂ) =
        ((if modular_j_invariant_ratio (ofComplex ((a * (τ₂ : ℂ) + b) / d)) = modular_j_invariant_ratio τ₁ then j_invariant_order τ₁ else 0 : ℕ) :
          ℕ∞) := by
  set L : ℂ → ℂ := fun z => ((a : ℂ) * z + b) / d with hL
  have block_sign_matrix : (a : ℂ) / d ≠ 0 := div_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hd.ne')
  have h_first_proj : L τ₂ = (((a : ℝ) / d : ℝ) : ℂ) * τ₂ + (((b : ℝ) / d : ℝ) : ℂ) := by
    simp only [hL]; push_cast; field_simp
  have hw : 0 < (L τ₂).im := by
    rw [h_first_proj]; simp only [Complex.add_im, Complex.ofReal_im, add_zero,
      Complex.mul_im, Complex.ofReal_re, zero_mul]
    have : (0 : ℝ) < a / d := by positivity
    have := τ₂.im_pos
    simp only [UpperHalfPlane.coe_im] at *
    positivity
  set w₀ : ℍ := ⟨L τ₂, hw⟩ with w_zero_def
  have hw₀ : ofComplex (L τ₂) = w₀ := ofComplex_apply_of_im_pos hw
  set φ : ℂ → ℂ := fun w => modular_j_invariant_ratio (ofComplex w) - modular_j_invariant_ratio τ₁ with phi_def
  have hφ : AnalyticAt ℂ φ (L τ₂) := by
    have h1 := analytic_at_j_difference hO w₀
    have h2 : φ = fun w => (modular_j_invariant_ratio (ofComplex w) - modular_j_invariant_ratio w₀) + (modular_j_invariant_ratio w₀ - modular_j_invariant_ratio τ₁) := by
      funext w; simp only [φ]; ring
    rw [h2]; exact h1.add analyticAt_const
  have h_theta_4 : HasDerivAt L ((a : ℂ) * 1 / d) (τ₂ : ℂ) :=
    (((hasDerivAt_id (τ₂ : ℂ)).const_mul (a : ℂ)).add_const (b : ℂ)).div_const (d : ℂ)
  have h_analytic_on_ball : AnalyticAt ℂ L (τ₂ : ℂ) := by fun_prop
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z : ℂ => modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
      =ᶠ[𝓝 (τ₂ : ℂ)] -(φ ∘ L) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos] with z hz
    have hz' : 0 < z.im := hz
    simp [φ, hL, ofComplex_apply_of_im_pos hz']
  refine ⟨((hφ.comp h_analytic_on_ball).neg).congr homogeneous_form_eval_diophantine_approximation_main_2.symm, ?_⟩
  rw [analyticOrderAt_congr homogeneous_form_eval_diophantine_approximation_main_2, analyticOrderAt_neg,
    analyticOrderAt_comp_of_deriv_ne_zero h_analytic_on_ball (by rw [h_theta_4.deriv]; simpa using block_sign_matrix)]
  split_ifs with hj
  · have h2 : φ = fun w => modular_j_invariant_ratio (ofComplex w) - modular_j_invariant_ratio w₀ := by
      funext w; simp only [φ]; rw [← hw₀, hj]
    rw [h2, analytic_order_j_difference hO w₀, j_invariant_order_well_defined (hw₀ ▸ hj)]
  · refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
    simpa [φ, sub_eq_zero] using hj

theorem analytic_order_product_j_differences (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (τ₁ τ₂ : ℍ) {C : ℂ} (hC : C ≠ 0)
    (e : ℕ × ℕ × ℕ → ℕ) :
    analyticOrderAt (fun z : ℂ => C * ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
      (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x)
        (τ₂ : ℂ) =
      ((∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ factorization_triples k, e x *
        (if modular_j_invariant_ratio (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modular_j_invariant_ratio τ₁ then j_invariant_order τ₁ else 0) :
          ℕ) : ℕ∞) := by
  have hpos : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ factorization_triples k, 0 < x.1 ∧ 0 < x.2.2 := by
    intro k hk x hx
    simp only [factorization_triples, Finset.mem_filter] at hx
    have from_membership := (Finset.mem_Icc.mp hk).1
    have h := hx.2.1
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_⟩ <;>
      simp [h0] at h <;> omega
  have hfac := fun k hk x hx =>
    analytic_order_j_mobius_transform hO τ₁ τ₂ (b := x.2.1) (hpos k hk x hx).1 (hpos k hk x hx).2
  have hinner : ∀ k ∈ Finset.Icc 1 m₀, AnalyticAt ℂ (fun z : ℂ => ∏ x ∈ factorization_triples k,
      (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x)
        (τ₂ : ℂ) := fun k hk =>
    Finset.analyticAt_fun_prod _ fun x hx => (hfac k hk x hx).1.pow _
  have H_product_rule : (fun z : ℂ => C * ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
      (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x) =
      (fun _ => C) * fun z : ℂ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
      (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x := rfl
  rw [H_product_rule, analyticOrderAt_mul analyticAt_const (Finset.analyticAt_fun_prod _ hinner),
    analytic_order_product _ _ _ hinner]
  have valuation_compat_3 : analyticOrderAt (fun _ : ℂ => C) (τ₂ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hC)
  rw [valuation_compat_3, zero_add, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [analytic_order_product (factorization_triples k) (fun x (z : ℂ) =>
      (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x) _
      fun x hx => (hfac k hk x hx).1.pow _, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hp := analyticOrderAt_pow (hfac k hk x hx).1 (e x)
  rw [(hfac k hk x hx).2, nsmul_eq_mul] at hp
  rw [Nat.cast_mul]
  exact hp

theorem bounded_order_implies_individual_bound {ι : Type*} (s : Finset ι) (o : ι → ℕ∞) (L : ι → ℕ) {i : ι}
    (hi : i ∈ s) (hL : ∀ j ∈ s, (L j : ℕ∞) ≤ o j)
    (hsum : ∑ j ∈ s, o j ≤ ((∑ j ∈ s, L j : ℕ) : ℕ∞)) : o i ≤ L i := by
  classical
  rw [← Finset.add_sum_erase s o hi, ← Finset.add_sum_erase s L hi, Nat.cast_add] at hsum
  have h2 : ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) ≤ ∑ j ∈ s.erase i, o j := by
    rw [Nat.cast_sum]; exact Finset.sum_le_sum fun j hj => hL j (Finset.mem_of_mem_erase hj)
  have h3 : o i + ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) ≤
      (L i : ℕ∞) + ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) :=
    le_trans (by gcongr) hsum
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h3

end valuation_height_bounds_4
