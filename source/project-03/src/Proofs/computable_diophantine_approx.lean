import Proofs.conjugate_approximation
import Proofs.diophantine_trig_bound

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

def diophantine_approximation_property_exponential_and_computability_lemmas (a b c g κ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a' : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a' u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      total_degree_plus_one β Q = 6 → ¬c_special_form 7 β Q → ¬eventually_nonneg_dominant β Q → ¬some_negative_dominant β Q →
        ∃ (l z : ℂ) (A B C g₀ : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / ((a k H : ℝ) + 1) ≤ A ∧
          A ≤ b k H ∧ |B| ≤ b k H ∧ |C| ≤ c k H ∧
          (∀ q : ℕ, 0 < q → 1 / ((κ k H : ℝ) + 1) ^ q ≤ ‖l ^ q - 1‖) ∧
          (∀ m : ℕ, l ^ m ≠ z → 1 / ((κ k H : ℝ) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖) ∧
          (1 / ((g k H : ℝ) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) ∧
          ∀ (x : ℝ) (m : ℕ), dominant_term_real_part β Q x m = max_abs_char_root β ^ m *
            ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀)

def computable_diophantine_approximation_exponential_and_computability_lemmas : Prop :=
  ∃ a b c g κ : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧ Computable₂ g ∧
    Computable₂ κ ∧ diophantine_approximation_property_exponential_and_computability_lemmas a b c g κ

private theorem primrec_two_nat_pow_exponential_and_computability_lemmas : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_composition_of_six_functions {α : Type} [Primcodable α] {M a b c g κ : α → ℕ}
    (hM : Computable M) (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (hg : Computable g) (hκ : Computable κ) :
    Computable fun x => diophantine_upper_bound (M x) (a x) (b x) (c x) (g x) (κ x) := by
  have add := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_add.to_comp.comp hf hf' : Computable fun x => f x + f' x)
  have mul := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_mul.to_comp.comp hf hf' : Computable fun x => f x * f' x)
  have pow := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (primrec_two_nat_pow_exponential_and_computability_lemmas.to_comp.comp hf hf' : Computable fun x => f x ^ f' x)
  have card_le_pow_self := fun n : ℕ => (Computable.const n : Computable fun _ : α => n)
  unfold diophantine_upper_bound
  exact mul (card_le_pow_self 16) (pow hκ (add (add (add (add hM (mul hg (add (mul (card_le_pow_self 72) hb)
    (mul (card_le_pow_self 32) hc)))) (mul (card_le_pow_self 16) (pow hκ hM))) (mul (mul (card_le_pow_self 18) ha) hc)) (card_le_pow_self 24)))

theorem nonzero_discriminant_implies_positive_count {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : ∀ i, β i ≠ 0) (hD : total_degree_plus_one β Q = 6) : 0 < s ∧ 0 < max_abs_char_root β := by
  obtain ⟨i, hi⟩ : (dominant_roots_indices β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    simp [total_degree_plus_one, h] at hD
  refine ⟨Fin.pos i, ?_⟩
  have : ‖β i‖ = max_abs_char_root β := (Finset.mem_filter.mp hi).2
  rw [← this]
  exact norm_pos_iff.mpr (hβ i)

theorem opaque_implication_chain_three_hypotheses (computable_bound_2 : exists_computable_positive_bound) (neg_witness_pair : exists_computable_pair_bounded_negativity_witness)
    (bounding_constant_existence_2 : computable_diophantine_approximation_exponential_and_computability_lemmas) : exists_computable_bound_function := by
  obtain ⟨efficient_domain_existence, h_contradiction, hS⟩ := computable_bound_2
  obtain ⟨commute_p_n_p_l, W, h_intro_19, hW, hL⟩ := neg_witness_pair
  obtain ⟨a, b, c, g, κ, ha, hb, hc, hg, hκ, hP⟩ := bounding_constant_existence_2
  refine ⟨fun p => max (max p.1 (commute_p_n_p_l p.2.1 p.2.2) + W p.2.1 p.2.2)
    (diophantine_upper_bound (max p.1 (efficient_domain_existence p.2.1 p.2.2)) (a p.2.1 p.2.2 + 1) (b p.2.1 p.2.2)
      (c p.2.1 p.2.2) (g p.2.1 p.2.2 + 1) (κ p.2.1 p.2.2 + 1)), ?_, ?_⟩
  · have hN : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have hk : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have two := fun {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) =>
      (hf.comp hk hH : Computable fun p : ℕ × ℕ × ℕ => f p.2.1 p.2.2)
    have succ := fun {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) =>
      (Primrec.nat_add.to_comp.comp hf (Computable.const 1) :
        Computable fun p : ℕ × ℕ × ℕ => f p + 1)
    have height_max_height_cardinality_instances := fun {f f' : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hf' : Computable f') =>
      (Primrec.nat_max.to_comp.comp hf hf' : Computable fun p => max (f p) (f' p))
    exact height_max_height_cardinality_instances (Primrec.nat_add.to_comp.comp (height_max_height_cardinality_instances hN (two h_intro_19)) (two hW))
      (computable_composition_of_six_functions (height_max_height_cardinality_instances hN (two h_contradiction)) (succ (two ha)) (two hb) (two hc)
        (succ (two hg)) (succ (two hκ)))
  · intro N k H a' u hu r hr s β Q hf hD asymptotic_coefficient_limit hstab
    by_cases neg_dominant_case : some_negative_dominant β Q
    · obtain ⟨m, hm1, exponential_inverse_for_level_two, hneg⟩ := hL k H a' u hu r hr s β Q hf neg_dominant_case
        (max N (commute_p_n_p_l k H)) (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, le_trans exponential_inverse_for_level_two.le (le_max_left _ _), hneg⟩
    obtain ⟨hs, hρ⟩ := nonzero_discriminant_implies_positive_count hf.2.1 hD
    obtain ⟨l, z, A, B, C, g₀, hl, hz, hA, prod_in_weight_submodule, h_extra_bound_3, hC, l_ne_one, h_l_zero, p_j_eq_two_false, hV⟩ :=
      hP k H a' u hu r hr s β Q hf hD asymptotic_coefficient_limit hstab neg_dominant_case
    have cast_succ_eq_add_one : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := fun n => by push_cast; ring
    obtain ⟨m, hm1, exponential_inverse_for_level_two, hneg⟩ := diophantine_main_existence_exponential_and_computability_lemmas (a := a k H + 1) (g := g k H + 1)
      (κ := κ k H + 1) hl hz (Nat.succ_pos _) (by rw [cast_succ_eq_add_one]; exact hA) prod_in_weight_submodule h_extra_bound_3 hC (by omega)
      (by rw [cast_succ_eq_add_one]; exact l_ne_one) (by rw [cast_succ_eq_add_one]; exact h_l_zero)
      (p_j_eq_two_false.imp (fun h => ⟨Nat.succ_pos _, by rw [cast_succ_eq_add_one]; exact h⟩) id) (max N (efficient_domain_existence k H))
    refine ⟨m, le_trans (le_max_left _ _) hm1, le_trans exponential_inverse_for_level_two (le_max_right _ _), ?_⟩
    have h_finite_dim_2 : dominant_term_real_part β Q m m < 0 := by
      rw [hV]
      exact mul_neg_of_pos_of_neg (pow_pos hρ m) hneg
    have hpos := hS k H a' u hu r hr s β Q hf hs m (le_trans (le_max_right _ _) hm1)
    have : (u (double_factorial_bound_height_and_lattice_definitions k * m + r) : ℝ) < 0 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) h_finite_dim_2.le
      linarith
    exact_mod_cast this

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
