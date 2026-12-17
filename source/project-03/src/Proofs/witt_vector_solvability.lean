module
public import Proofs.bounded_height_diophantine

public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private theorem bounded_linear_form_estimate {L H : ℕ} (g a : Fin L → ℤ)
    (hg : ∀ r, |g r| ≤ factorial_power_bound_height_and_lattice_definitions_4 L H) (ha : ∀ r, |a r| ≤ H) :
    |∑ r, g r * a r| ≤ (extended_factorial_power_bound L H : ℤ) := by
  have hF : (0 : ℤ) ≤ factorial_power_bound_height_and_lattice_definitions_4 L H := by positivity
  calc |∑ r, g r * a r| ≤ ∑ r, |g r * a r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin L, (factorial_power_bound_height_and_lattice_definitions_4 L H : ℤ) * H := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hg r) (ha r) (abs_nonneg _) hF
    _ = (L : ℤ) * ((factorial_power_bound_height_and_lattice_definitions_4 L H : ℤ) * H) := by simp
    _ ≤ (extended_factorial_power_bound L H : ℤ) := by
        simp only [extended_factorial_power_bound]
        push_cast
        nlinarith [hF, (Nat.cast_nonneg L : (0 : ℤ) ≤ L), (Nat.cast_nonneg H : (0 : ℤ) ≤ H)]

private theorem option_elimination_identity {s L : ℕ} (f : Fin L → ℤ) (C : Fin L → Fin s → ℤ)
    (b : Fin L → ℤ) (q : Fin s → ℕ) (e : Option (Fin s) → ℕ) :
    ∑ i : Option (Fin s), (Option.elim i (-∑ r, f r * b r) fun j => ∑ r, f r * C r j) *
        ((Option.elim i 1 q : ℕ) : ℤ) ^ e i =
      -∑ r, f r * (b r - ∑ j, C r j * (q j : ℤ) ^ e (some j)) := by
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Nat.cast_one, one_pow, mul_one, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  ring

private theorem exponent_shift_preserves_vanishing {ι : Type} (c : ι → ℤ) (p e e' : ι → ℕ) (I : Finset ι)
    (δ : ℕ) (hp : ∀ i, p i ≠ 0) (hI : ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i))
    (hsum : ∑ i ∈ I, c i * (p i : ℤ) ^ e i = 0) : ∑ i ∈ I, c i * (p i : ℤ) ^ e' i = 0 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have key : ∀ i ∈ I, c i * (p i : ℤ) ^ e i = (p i₀ : ℤ) ^ δ * (c i * (p i : ℤ) ^ e' i) := by
    intro i hi
    rw [(hI i hi).1, pow_add]
    rcases Nat.eq_zero_or_pos δ with h | h
    · subst h
      ring
    · rw [(hI i₀ hi₀).2 h i hi]
      ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ (by exact_mod_cast hp i₀))

private theorem partition_sum_zero {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℤ)
    (P : Finset (Finset ι)) (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J)
    (h_claim : ∀ I ∈ P, ∑ i ∈ I, y i = 0) (hout : ∀ i, (∀ I ∈ P, i ∉ I) → y i = 0) :
    ∑ i, y i = 0 := by
  have hsub := Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) (f := y) (by
    intro i _ hi
    refine hout i fun I hI h_upper_bound_12 => hi (Finset.mem_biUnion.2 ⟨I, hI, h_upper_bound_12⟩))
  rw [← hsub, Finset.sum_biUnion (fun I hI J left_kernel_of_one_minus_eps hIJ => hdisj I hI J left_kernel_of_one_minus_eps hIJ)]
  exact Finset.sum_eq_zero h_claim

theorem witt_vector_main_theorem_implication (A : ℕ → ℕ) : main_theorem_implication_height_and_lattice_definitions A := by
  intro h_intro_var_31 hPow h_main_2 h_approximation_3 h_last_component_9 s L D H q C C' b hq h_remainder_bound hC hC' hb n z h_solution_exists
  obtain ⟨M, f, omega1_relation, hMb, hfb, hiff, -⟩ := h_intro_var_31 L D H C' hC'
  let c : Fin L → Option (Fin s) → ℤ := fun l i =>
    Option.elim i (-∑ r, f l r * b r) fun j => ∑ r, f l r * C r j
  let p : Option (Fin s) → ℕ := fun i => Option.elim i 1 q
  let e : Option (Fin s) → ℕ := fun i => Option.elim i 0 n
  let y : Fin L → Option (Fin s) → ℤ := fun l i => c l i * (p i : ℤ) ^ e i
  have hp0 : ∀ i, p i ≠ 0 := by
    rintro (_ | j)
    · exact one_ne_zero
    · exact (hq j).ne_zero
  have hz : ∀ r, ∑ d, C' r d * z d = b r - ∑ j, C r j * (q j : ℤ) ^ n j := by
    intro r
    linarith [h_solution_exists r]
  have h_bound_90 := ((hiff _).1 ⟨z, hz⟩).1
  have hy : ∀ l, ∑ i, y l i = 0 := by
    intro l
    simp only [y, c, p]
    rw [option_elimination_identity (f l) C b q e]
    simp [e, h_bound_90 l]
  choose P h_min_prime h_choose_p h_ej_bound using fun l => h_main_2 ℤ (Option (Fin s)) (y l) (hy l)
  have hcb : ∀ l i, |c l i| ≤ (extended_factorial_power_bound L H : ℤ) := by
    rintro l (_ | j)
    · simp only [c, Option.elim_none, abs_neg]
      exact bounded_linear_form_estimate _ _ (hfb l) hb
    · exact bounded_linear_form_estimate _ _ (hfb l) fun r => hC r j
  have h_reindex : ∀ I ∈ Finset.univ.biUnion P, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < exponential_bound_height_and_lattice_definitions A s (extended_factorial_power_bound L H) (H + 1)) ∧
        (p i = p j → e i < e j + exponential_bound_height_and_lattice_definitions A s (extended_factorial_power_bound L H) (H + 1)) := by
    intro I hI
    obtain ⟨l, -, lead_index_eq⟩ := Finset.mem_biUnion.1 hI
    refine h_approximation_3 s (extended_factorial_power_bound L H) (H + 1) (Option (Fin s)) (by simp) (c l) p e I (hcb l) ?_ ?_
      (h_min_prime l I lead_index_eq)
    · rintro (_ | j)
      · exact Or.inl rfl
      · exact Or.inr (hq j)
    · rintro (_ | j)
      · simp [p]
      · exact (h_remainder_bound j).trans (Nat.le_succ H)
  obtain ⟨e', coroot_commutes_with_other_e, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hshift⟩ := h_last_component_9 (Option (Fin s)) p e (Finset.univ.biUnion P)
    (exponential_bound_height_and_lattice_definitions A s (extended_factorial_power_bound L H) (H + 1)) (factorial_power_bound_height_and_lattice_definitions_4 L H) (factorial_power_bound_height_and_lattice_definitions_4 L H).factorial
    (Nat.factorial_pos _) h_reindex
  let n' : Fin s → ℕ := fun j => e' (some j)
  let w' : Fin L → ℤ := fun r => b r - ∑ j, C r j * (q j : ℤ) ^ n' j
  have h_p_adic_indep : ∀ l, ∑ r, f l r * w' r = 0 := by
    intro l
    have hsum : ∑ i, c l i * (p i : ℤ) ^ e' i = 0 := by
      refine partition_sum_zero _ (P l) (h_choose_p l) (fun I hI => ?_) (fun i hi => ?_)
      · obtain ⟨δ, hδ⟩ := hshift I (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hI⟩)
        exact exponent_shift_preserves_vanishing (c l) p e e' I δ hp0 hδ (h_min_prime l I hI).2.2.1
      · have hyi : y l i = 0 := by
          by_contra kernel_nonzero
          obtain ⟨I, hI, h_upper_bound_12⟩ := h_ej_bound l i kernel_nonzero
          exact hi I hI h_upper_bound_12
        have hci : c l i = 0 :=
          (mul_eq_zero.1 hyi).resolve_right (pow_ne_zero _ (by exact_mod_cast hp0 i))
        simp [hci]
    simp only [c, p] at hsum
    rw [option_elimination_identity (f l) C b q e'] at hsum
    simpa [w', n'] using hsum
  have hres : ∀ r, M ∣ w' r - ∑ d, C' r d * z d := by
    intro r
    have hdiff : w' r - ∑ d, C' r d * z d =
        ∑ j, C r j * ((q j : ℤ) ^ n j - (q j : ℤ) ^ n' j) := by
      rw [hz r]
      simp only [w', mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
    obtain ⟨hle, ⟨t, ht⟩, ideal_restriction_norm_bound⟩ := coroot_commutes_with_other_e (some j)
    rcases hle.lt_or_eq with hlt | heq
    · have hn : n j = n' j + t * (factorial_power_bound_height_and_lattice_definitions_4 L H).factorial := by
        have := Nat.eq_add_of_sub_eq hle ht
        simp only [e, Option.elim_some] at this
        rw [this, mul_comm]
        ring
      rw [hn]
      exact hPow (q j) M (factorial_power_bound_height_and_lattice_definitions_4 L H) omega1_relation hMb (n' j) t (ideal_restriction_norm_bound hlt).1
    · have hn : n' j = n j := heq
      rw [hn, sub_self]
      exact dvd_zero M
  obtain ⟨z', hz'⟩ := (hiff w').2 ⟨h_p_adic_indep, z, hres⟩
  refine ⟨n', z', fun r => ?_, fun j => ?_⟩
  · have := hz' r
    simp only [w'] at this
    linarith
  · have h1 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (some j) (hq j).ne_one
    simp only [Fintype.card_option, Fintype.card_fin] at h1
    have h2 : (s + 1) * exponential_bound_height_and_lattice_definitions A s (extended_factorial_power_bound L H) (H + 1) ≤
        (s + 2) * exponential_bound_height_and_lattice_definitions A s (extended_factorial_power_bound L H) (H + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [auxiliary_height_bound_height_and_lattice_definitions]
    exact h1.trans (by omega)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
