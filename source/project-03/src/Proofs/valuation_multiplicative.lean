module
public import Proofs.nonarchimedean_height_det

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_of_prime_positive {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) :
    0 < valuation_log_val w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [valuation_log_val]
  omega

private theorem valuation_antitone_on_val_ordering {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : valuation_log_val w z ≤ valuation_log_val w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [valuation_log_val, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem valuation_mul_brunn_minkowski_lattice {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    valuation_log_val w (y * z) = valuation_log_val w y + valuation_log_val w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [valuation_log_val, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem valuation_additive_over_finset_prod {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : valuation_log_val w (∏ i ∈ t, f i) = ∑ i ∈ t, valuation_log_val w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [valuation_log_val]
  | insert a t ha ih =>
    have h_prod_bound_2 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      valuation_mul_brunn_minkowski_lattice (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 h_prod_bound_2), ih h_prod_bound_2]

private theorem valuation_unit_invariant {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    valuation_log_val w (u • y) = valuation_log_val w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, valuation_log_val, Units.smul_def]

theorem height_det_bound_proved : height_det_bound_nonarchimedean_height_main := by
  intro L _ _ w q s N β ℓ hw hℓ hN det_bound_divisibility
  classical
  have hc : (0 : ℝ) < (valuation_log_val w (q : L) : ℝ) := by exact_mod_cast valuation_of_prime_positive hw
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
  have add_order_eq_n : valuation_log_val w (t σ) = ∑ i, valuation_log_val w (N (σ i) i) := by
    rw [h_t_def, valuation_unit_invariant, valuation_additive_over_finset_prod _ _ fun i _ => hentry i]
  have h1 : normalized_valuation_ratio_core_diophantine_approximation w q (t σ) ≤ normalized_valuation_ratio_core_diophantine_approximation w q N.det := by
    have := valuation_antitone_on_val_ordering det_bound_divisibility ht hle
    unfold normalized_valuation_ratio_core_diophantine_approximation
    gcongr
  have h2 : normalized_valuation_ratio_core_diophantine_approximation w q (t σ) = ∑ i, normalized_valuation_ratio_core_diophantine_approximation w q (N (σ i) i) := by
    simp only [normalized_valuation_ratio_core_diophantine_approximation, add_order_eq_n, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, normalized_valuation_ratio_core_diophantine_approximation w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
