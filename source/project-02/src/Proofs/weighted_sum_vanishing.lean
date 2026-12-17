import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module

namespace pair_weighted_sum_vanishing

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem place_vanishes_at_power (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : P.upper_tail_sup 0 a) (m : ℕ) :
    P.upper_tail_sup 0 (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by rw [pow_zero, P.height_one_valuation_one hL.valuation_log_index_multiplicative_height_valuation_decompositio])
  | succ m ih => simpa [pow_succ] using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio ih ha

theorem weighted_sum_vanishing_implies_first_coeff_zero (hL : conjecture_bundle_reduced_basis_valuation) {s s' : F} {Γ : Finset (valuation_subring_data_reduced_basis_valuation k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.to_fin_conversion s = 1 ∧ P.to_fin_conversion s' = 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.upper_tail_sup 0 w) ∧ ((∀ P ∈ Γ, P.upper_tail_sup 1 w) → w = 0))
    (n : ℕ) (w : Fin (n + 1) → F) (hw : ∀ i, w i ∈ W)
    (h : ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0) : w 0 = 0 := by
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  refine (hW _ (hw 0)).2 fun P hP => ?_
  obtain ⟨h1, h0⟩ := hΓ P hP
  have hs1 : P.upper_tail_sup 1 s := Or.inr h1.ge
  have hs0 : P.upper_tail_sup 0 s := P.val_mono_valuation_algebraic_properties_3 (by norm_num) hs1
  have place_pos : P.upper_tail_sup 0 s' := Or.inr h0.ge
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ] at h
  have h_prod_bound : P.upper_tail_sup 1 (∑ i : Fin n, s ^ ((i : ℕ) + 1) * s' ^ (n - ((i : ℕ) + 1)) * w i.succ) := by
    refine P.valuation_sum_of_each_ge hL.multiplicative_to_additive_valuation _ 1 _ fun i _ => ?_
    have hp : P.upper_tail_sup (0 + 1) (s ^ (i : ℕ) * s) := P.field_valuation_mul hM (place_vanishes_at_power hL P hs0 _) hs1
    rw [← pow_succ] at hp
    have := P.field_valuation_mul hM (P.field_valuation_mul hM hp (place_vanishes_at_power hL P place_pos (n - ((i : ℕ) + 1))))
      ((hW _ (hw i.succ)).1 P hP)
    exact P.val_mono_valuation_algebraic_properties_3 (by norm_num) this
  have hhead : P.upper_tail_sup 1 (s' ^ n * w 0) := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact P.val_neg_valuation_algebraic_properties_3 hM h_prod_bound
  by_cases hw0 : w 0 = 0
  · exact Or.inl hw0
  rcases hhead with hz | hz
  · exact absurd hz (mul_ne_zero (pow_ne_zero _ hs') hw0)
  refine Or.inr ?_
  rw [hM k F P _ _ (pow_ne_zero _ hs') hw0, P.valuation_nat_pow_scales hM hs', h0, mul_zero, zero_add] at hz
  exact hz

theorem weighted_sum_all_coeffs_zero (hL : conjecture_bundle_reduced_basis_valuation) {s s' : F} {Γ : Finset (valuation_subring_data_reduced_basis_valuation k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.to_fin_conversion s = 1 ∧ P.to_fin_conversion s' = 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.upper_tail_sup 0 w) ∧ ((∀ P ∈ Γ, P.upper_tail_sup 1 w) → w = 0)) (n : ℕ) :
    ∀ w : Fin (n + 1) → F, (∀ i, w i ∈ W) →
      ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0 → ∀ i, w i = 0 := by
  induction n with
  | zero =>
    intro w hw h i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact weighted_sum_vanishing_implies_first_coeff_zero hL hΓ hs' hW 0 w hw h
  | succ n ih =>
    intro w hw h
    have h0 := weighted_sum_vanishing_implies_first_coeff_zero hL hΓ hs' hW (n + 1) w hw h
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h
    have hsum : s * ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i.succ = 0 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    have h_prod_bound := ih (fun i => w i.succ) (fun i => hw _) ((mul_eq_zero.mp hsum).resolve_left hs)
    intro i
    exact Fin.cases h0 h_prod_bound i

def proj_le (s s' : F) (W : Submodule k F) (n : ℕ) : (Fin (n + 1) → W) →ₗ[k] F where
  toFun w := ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F)
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

end pair_weighted_sum_vanishing

open pair_weighted_sum_vanishing in
theorem lattice_reduction_implies_hyperfilter_extension : lattice_axioms_implies_hyperfilter_extension := by
  intro hL k F _ _ _ _ s s' Γ W n hs hs' hΓ h_sign_zmod2 hW
  have hinj : Function.Injective (proj_le s s' W n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) = 0 at hw
    have h0 := weighted_sum_all_coeffs_zero hL hΓ hs hs' hW n (fun i => (w i : F)) (fun i => (w i).2) hw
    funext i
    exact Subtype.ext (h0 i)
  have hmem : ∀ x ∈ ({s, s'} : Set F), x ∈ Submodule.span k {s, s'} := fun x hx =>
    Submodule.subset_span hx
  have hrange : LinearMap.range (proj_le s s' W n) ≤
      (Submodule.span k {s, s'} ^ n * W : Submodule k F) := by
    rintro _ ⟨w, rfl⟩
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ (w i).2
    have hp := Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (hmem s (by simp)) (i : ℕ))
      (Submodule.pow_mem_pow _ (hmem s' (by simp)) (n - i))
    rwa [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)] at hp
  have : Module.Finite k (Submodule.span k {s, s'} ^ n * W : Submodule k F) :=
    Module.Finite.iff_fg.mpr ((Submodule.FG.pow (Submodule.fg_span (Set.toFinite _)) n).mul
      (Module.Finite.iff_fg.mp h_sign_zmod2))
  calc (n + 1) * finrank k W = finrank k (Fin (n + 1) → W) := by
        simp [Module.finrank_pi_fintype]
    _ = finrank k (LinearMap.range (proj_le s s' W n)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ _ := Submodule.finrank_mono hrange

end bounded_height_framework.reduced_basis_valuation.Pair
