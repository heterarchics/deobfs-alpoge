import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open reduced_basis_valuation

namespace valuation_finset_prod_and_pow

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (y : valuation_subring_data_reduced_basis_valuation k K)

theorem valuation_product_closure (hM : valuation_multiplicative_reduced_basis_valuation) {ι : Type} (t : Finset ι) (n : ℤ) (f : ι → K)
    (h : ∀ j ∈ t, y.upper_tail_sup n (f j)) : y.upper_tail_sup (t.card * n) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr (by simp [y.height_one_valuation_one hM])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := y.field_valuation_mul hM (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact y.val_mono_valuation_algebraic_properties_3 (le_of_eq (by push_cast; ring)) this

theorem valuation_pow_multiple (hM : valuation_multiplicative_reduced_basis_valuation) {n : ℤ} {a : K} (ha : y.upper_tail_sup n a) (m : ℕ) : y.upper_tail_sup (m * n) (a ^ m) := by
  have := valuation_product_closure y hM (Finset.range m) n (fun _ => a) (fun _ _ => ha)
  simpa using this

end valuation_finset_prod_and_pow

open valuation_finset_prod_and_pow in
theorem valuation_additive_instance : val_prop_5 := by
  intro hc hO hT k K _ _ _ _ X s b hb w φ hφ i
  have hM := hc.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hc.multiplicative_to_additive_valuation
  have hC := hc.trivial_on_base
  obtain ⟨-, -, -, -, hy⟩ := hO k K X s b hb
  have hφ' : ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup (-((w : ℤ) * X.K y)) φ := by
    intro y
    have := ((hc.valuation_ring_membership k K _ φ).1 hφ) y
    simpa using this
  have hfin : ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 (φ * minimal_poly_product X b ^ w) := by
    intro y hx
    have h1 := hc.val_residue_approx k K y X.x hx
    obtain ⟨-, -, hK, hnb, -⟩ := (hy y).2 (y.val X.x) h1
    have hz : ∀ j, y.upper_tail_sup 0 (X.x - algebraMap k K (b j)) := fun j => y.val_sub_valuation_algebraic_properties_3 hM hA hx (y.zero_algebraMap hC _)
    have h_deriv_formula : y.upper_tail_sup (X.K y) (minimal_poly_product X b) := by
      by_cases hr : y.val X.x ∈ Set.range b
      · obtain ⟨i₀, hi₀⟩ := hr
        unfold minimal_poly_product
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := y.field_valuation_mul hM (n := y.to_fin_conversion (X.x - algebraMap k K (b i₀))) (Or.inr le_rfl)
          (valuation_product_closure y hM (Finset.univ.erase i₀) 0 _ fun j _ => hz j)
        refine y.val_mono_valuation_algebraic_properties_3 ?_ h2
        rw [hK, hi₀]
        omega
      · rw [hnb hr]
        have := valuation_product_closure y hM Finset.univ 0 _ fun j _ => hz j
        simpa [minimal_poly_product] using this
    have := y.field_valuation_mul hM (hφ' y) (valuation_pow_multiple y hM h_deriv_formula w)
    exact y.val_mono_valuation_algebraic_properties_3 (le_of_eq (by ring)) this
  have hinf : ∀ y : valuation_subring_data_reduced_basis_valuation k K, ¬y.upper_tail_sup 0 X.x →
      y.upper_tail_sup (2 * w - w * s) (φ * minimal_poly_product X b ^ w) ∧ y.to_fin_conversion X.x = -1 := by
    intro y hx
    obtain ⟨hK, ho⟩ := (hy y).1 hx
    have h_deriv_formula : y.upper_tail_sup (s * (-1)) (minimal_poly_product X b) := by
      have := valuation_product_closure y hM Finset.univ (-1) (fun j => X.x - algebraMap k K (b j))
        fun j _ => Or.inr (le_of_eq (ho (b j)).symm)
      simpa [minimal_poly_product] using this
    have h_z_eval := hφ' y
    rw [hK] at h_z_eval
    refine ⟨y.val_mono_valuation_algebraic_properties_3 (le_of_eq (by ring)) (y.field_valuation_mul hM h_z_eval (valuation_pow_multiple y hM h_deriv_formula w)), ?_⟩
    simpa using ho 0
  obtain ⟨h_symplectic_invariance, total_coeff_degree⟩ := hT k K X ((φ * minimal_poly_product X b ^ w) ^ i) fun y hx => by
    simpa using valuation_pow_multiple y hM (hfin y hx) i
  refine ⟨h_symplectic_invariance, total_coeff_degree _ fun y hx => ?_⟩
  obtain ⟨independent_on_Z, add_order_eq_n⟩ := hinf y hx
  refine y.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) (valuation_pow_multiple y hM independent_on_Z i)
  rw [add_order_eq_n]
  push_cast [Nat.cast_sub hb.two]
  ring

end bounded_height_framework.scheme_height_bounds.Val
