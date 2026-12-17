import Proofs.schanuel_height_determinant

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_log_of_natural_positive {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q)
    :
    0 < number_field_height_closure.height_one_valuation_log w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [number_field_height_closure.height_one_valuation_log]
  omega

private theorem valuation_antitone_in_valuation_order {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : number_field_height_closure.height_one_valuation_log w z ≤
        number_field_height_closure.height_one_valuation_log w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [number_field_height_closure.height_one_valuation_log, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem valuation_mul_valuation_padic_decomposition {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (y * z) = number_field_height_closure.height_one_valuation_log w y + number_field_height_closure.height_one_valuation_log w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [number_field_height_closure.height_one_valuation_log, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem valuation_of_finite_product_schanuel_height_assembly {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : number_field_height_closure.height_one_valuation_log w (∏ i ∈ t, f i) = ∑ i ∈ t, number_field_height_closure.height_one_valuation_log
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [number_field_height_closure.height_one_valuation_log]
  | insert a t ha ih =>
    have h_prod_bound_2 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      valuation_mul_valuation_padic_decomposition (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 h_prod_bound_2), ih h_prod_bound_2]

private theorem valuation_invariant_under_units {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    number_field_height_closure.height_one_valuation_log w (u • y) = number_field_height_closure.height_one_valuation_log w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, number_field_height_closure.height_one_valuation_log, Units.smul_def]

theorem determinant_height_inequality_schanuel_height_assembly_2 : determinant_height_inequality_schanuel_height_assembly_3 := by
  intro L _ _ w q s N β ℓ hw hℓ hN det_bound_divisibility
  classical
  have hc : (0 : ℝ) < (number_field_height_closure.height_one_valuation_log w (q : L) : ℝ) := by exact_mod_cast valuation_log_of_natural_positive hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with h_t_def
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact det_bound_divisibility ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have H_product_rule : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [h_t_def, h])
    exact fun i => Finset.prod_ne_zero_iff.1 H_product_rule i (Finset.mem_univ i)
  have add_order_eq_n : number_field_height_closure.height_one_valuation_log w (t σ) = ∑ i, number_field_height_closure.height_one_valuation_log w (N (σ i) i) := by
    rw [h_t_def, valuation_invariant_under_units, valuation_of_finite_product_schanuel_height_assembly _ _ fun i _ => hentry i]
  have h1 : number_field_height_closure.valuation_ratio w q (t σ) ≤ number_field_height_closure.valuation_ratio w q N.det := by
    have := valuation_antitone_in_valuation_order det_bound_divisibility ht hle
    unfold number_field_height_closure.valuation_ratio
    gcongr
  have h2 : number_field_height_closure.valuation_ratio w q (t σ) = ∑ i, number_field_height_closure.valuation_ratio w q (N (σ i) i) :=
      by
    simp only [number_field_height_closure.valuation_ratio, add_order_eq_n, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, number_field_height_closure.valuation_ratio w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
