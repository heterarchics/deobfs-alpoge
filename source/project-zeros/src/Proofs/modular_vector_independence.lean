module
public import Proofs.zmod_approximation_equidistribution
public import Proofs.event_probability_bounds

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def shifted_sequence_tail (n' : ℕ) (ℓ : ℕ → product_finite_type → ℤ) (j : ℕ) : product_finite_type → (Fin (n' - j) → ℤ) := fun ω i => ℓ (j + i) ω

def fin_snoc_equiv_succ (j m : ℕ) : (Fin j → ZMod m) × ZMod m ≃ (Fin (j + 1) → ZMod m) where
  toFun p := Fin.snoc (α := fun _ => ZMod m) p.1 p.2
  invFun g := (Fin.init g, g (Fin.last j))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv g := by simp [Fin.snoc_init_self]

theorem independence_of_shifted_sequences {n' : ℕ} {ℓ : ℕ → product_finite_type → ℤ} {j : ℕ} (hj : j < n') :
    measurable_wrt (shifted_pair (ℓ j) (shifted_sequence_tail n' ℓ (j + 1))) (shifted_sequence_tail n' ℓ j) := by
  intro ω ω' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [shifted_sequence_tail, Nat.add_zero] at h0
  refine Prod.ext h0 (funext fun i => ?_)
  have h3 := congrFun h ⟨(i : ℕ) + 1, by omega⟩
  simp only [shifted_sequence_tail] at h3 ⊢
  rwa [show j + ((i : ℕ) + 1) = j + 1 + i by omega] at h3

theorem zmod_lift_measurable {Q : ℕ} [NeZero Q] (Y : product_finite_type → ZMod Q) : measurable_wrt Y (lift_vec_to_O Y) := by
  intro ω ω' h
  simp only [lift_vec_to_O, Nat.cast_inj] at h
  exact ZMod.val_injective Q h

theorem existence_of_good_modular_vector (n' m : ℕ) [NeZero m] (ℓ : ℕ → product_finite_type → ℤ) (ε : ℕ → ℝ)
    (hY : ∀ j < n', ∃ (Q : ℕ) (_ : NeZero Q) (Y : product_finite_type → ZMod Q), uniform_random_variable Y ∧ ℓ j = lift_vec_to_O Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n', Indep (ℓ j) (shifted_sequence_tail n' ℓ (j + 1))) :
    ∃ G : product_finite_type → (Fin n' → ZMod m), uniform_random_variable G ∧ ∀ j : Fin n', probability_x (fun ω => G ω j ≠ slice_by_fixed_q m (ℓ j) ω) ≤ ε j := by
  have hloc : ∀ j ≤ n', Loc (shifted_sequence_tail n' ℓ j) := by
    intro j hj
    exact Loc.iInf_mem_x fun i => (hI (j + i) (by omega)).1
  suffices h : ∀ j ≤ n', ∃ G : product_finite_type → (Fin j → ZMod m), uniform_random_variable G ∧ Indep G (shifted_sequence_tail n' ℓ j) ∧
      ∀ i : Fin j, probability_x (fun ω => G ω i ≠ slice_by_fixed_q m (ℓ i) ω) ≤ ε i by
    obtain ⟨G, hG, -, he⟩ := h n' le_rfl
    exact ⟨G, hG, he⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ i => i.elim0, ⟨modular_update_probability.loc_const _, fun c => ?_⟩, ?_, fun i => i.elim0⟩
    · rw [show Fintype.card (Fin 0 → ZMod m) = 1 by simp]
      rw [independent_family_measure.probability_of_true_event fun ω => Subsingleton.elim _ _]
      norm_num
    · exact (modular_update_probability.indep_trivial (hloc 0 (Nat.zero_le _))).symm.mono (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ h => h)
  | succ j ih =>
    intro hj
    obtain ⟨G, h_unipotent_radical_subgroup, coeff_zero_ne, const_fn_bound⟩ := ih (by omega)
    obtain ⟨Q, hQ, Y, h_det_is_unit_2, hℓ, hε⟩ := hY j (by omega)
    haveI := hQ
    have h1 : Indep G (shifted_pair (ℓ j) (shifted_sequence_tail n' ℓ (j + 1))) :=
      coeff_zero_ne.mono (fun _ _ h => h) (independence_of_shifted_sequences (by omega))
    obtain ⟨h2, h3⟩ := Indep.associativity_x h1 (hI j (by omega))
    have h_measurable_17 : measurable_wrt Y (ℓ j) := by rw [hℓ]; exact zmod_lift_measurable Y
    have h4 : Indep Y (shifted_pair G (shifted_sequence_tail n' ℓ (j + 1))) := h3.mono h_measurable_17 (fun _ _ h => h)
    obtain ⟨E, trunc_error_bound, h_eisenstein_data, sorted_enumeration_tail⟩ : ∃ E : product_finite_type → ZMod m, uniform_random_variable E ∧ Indep E (shifted_pair G (shifted_sequence_tail n' ℓ (j + 1))) ∧
        probability_x (fun ω => E ω ≠ slice_by_fixed_q m (ℓ j) ω) ≤ ε j := by
      by_cases h_m_ne_zero_2 : m ≤ Q
      · obtain ⟨E, saturation_connectedness_transfer, hu, hi, hp⟩ := decompose_finsupp_low_high h_m_ne_zero_2 h_det_is_unit_2 h4
        refine ⟨E, (indep_pair_iff_probabilistic_independence_bounds_3.mp hu).1, hi.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h), ?_⟩
        refine le_trans (modular_update_probability.entropy_monotone_in_event fun ω hω => ?_) (le_trans hp hε)
        intro heq
        apply hω
        show E ω = ((ℓ j ω : ℤ) : ZMod m)
        rw [hℓ, heq]
        simp [lift_vec_to_O]
      · obtain ⟨E, trunc_error_bound, h_eisenstein_data⟩ := exists_independent_rename (ZMod m) h4.2.1
        refine ⟨E, trunc_error_bound, h_eisenstein_data, le_trans (modular_update_probability.probability_at_most_one _) ?_⟩
        have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
        have : (1 : ℝ) ≤ m / Q := by
          rw [le_div_iff₀ q_pos_3, one_mul]
          exact_mod_cast (le_of_lt (not_le.mp h_m_ne_zero_2))
        linarith
    have hGE : Indep G E := (h_eisenstein_data.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)).symm
    refine ⟨fun ω => fin_snoc_equiv_succ j m (G ω, E ω), ?_, ?_, ?_⟩
    · exact independent_family_measure.indep_equiv_map (indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_unipotent_radical_subgroup, trunc_error_bound, hGE⟩) (fin_snoc_equiv_succ j m)
    · have h5 : Indep G (shifted_sequence_tail n' ℓ (j + 1)) := h2.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h)
      obtain ⟨reduction_coordinate_height_dichotomy, -⟩ := Indep.associativity_x h_eisenstein_data h5
      refine reduction_coordinate_height_dichotomy.mono (fun ω ω' h => ?_) (fun _ _ h => h)
      simp only [shifted_pair, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [fin_snoc_equiv_succ, Fin.snoc_last] using sorted_enumeration_tail
      · simpa [fin_snoc_equiv_succ, Fin.snoc_castSucc] using const_fn_bound i
end additive_combinatorics_sieve
