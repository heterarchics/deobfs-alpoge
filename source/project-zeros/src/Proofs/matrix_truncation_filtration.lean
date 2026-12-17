module

public import Proofs.tor_weight_filtration
import Proofs.matrix_degree_log_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {κ : Type} [Fintype κ] [DecidableEq κ]

namespace matrix_truncation_and_entropy

def matrix_inclusion_left (κ : Type) (a b : ℕ) : Matrix (Fin a × κ) (Fin (a + b) × κ) ℚ :=
  entropy_decomposition_determinant.ite_choice ℚ fun p : Fin a × κ => (Fin.castAdd b p.1, p.2)

def matrix_inclusion_right (κ : Type) (a b : ℕ) : Matrix (Fin b × κ) (Fin (a + b) × κ) ℚ :=
  entropy_decomposition_determinant.ite_choice ℚ fun p : Fin b × κ => (Fin.natAdd a p.1, p.2)

omit [Fintype κ] in
theorem row_selector_eq {m : ℕ} (j : Fin m) : single_column_matrix (κ := κ) j = entropy_decomposition_determinant.ite_choice ℚ fun k : κ => (j, k) := by
  ext k q
  simp only [single_column_matrix, entropy_decomposition_determinant.ite_choice, Matrix.of_apply]
  by_cases h : q = (j, k) <;> simp [h]

theorem truncation_membership {m : ℕ} {G : A.M.Sub (Fin m × κ)} {j : ℕ} {x : Fin m × κ → A.M.W} :
    x ∈ (truncated_submodule G j).1 ↔ x ∈ G.1 ∧ ∀ p : Fin m × κ, (p.1 : ℕ) < j → x p = 0 := by
  have key : ∀ p : Fin m × κ, entropy_decomposition_determinant.base_tag_true A.M.W (Matrix.of fun p q : Fin m × κ =>
      if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) x p = if (p.1 : ℕ) < j then x p else 0 := by
    intro p
    rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single p]
    · by_cases hp : (p.1 : ℕ) < j <;> simp [hp]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  unfold truncated_submodule
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [key, Pi.zero_apply]
  by_cases hp : (p.1 : ℕ) < j <;> simp [hp]

theorem truncation_preserves_property_matrix_truncation_and_entropy {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.sub_module_closure_inductive G) (j : ℕ) : A.sub_module_closure_inductive (truncated_submodule G j) :=
  matroid_structure_entropy_decomposition_determinant_3.good_closed_under_meet hG (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good)

theorem truncation_zero_identity {m : ℕ} (G : A.M.Sub (Fin m × κ)) : truncated_submodule G 0 = G := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ?_
  rw [truncation_membership]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩

theorem truncation_full_gives_bot {m : ℕ} (G : A.M.Sub (Fin m × κ)) : truncated_submodule G m = ⊥ := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ?_
  rw [truncation_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    funext p
    exact h p p.1.isLt
  · rintro rfl
    exact ⟨zero_mem _, fun _ _ => rfl⟩

theorem truncation_step_intersection {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : Fin m) :
    truncated_submodule G j ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (single_column_matrix (κ := κ) j) ⊥ = truncated_submodule G ((j : ℕ) + 1) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, truncation_membership, truncation_membership, row_selector_eq,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hx, h0⟩, h1⟩
    refine ⟨hx, fun p hp => ?_⟩
    rcases Nat.lt_or_ge (p.1 : ℕ) j with h | h
    · exact h0 p h
    · have e : p = (j, p.2) := Prod.ext (Fin.ext (show (p.1 : ℕ) = j by omega)) rfl
      rw [e]
      exact congrFun h1 p.2
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, fun p hp => h0 p (by omega)⟩,
      funext fun k => h0 (j, k) (show (j : ℕ) < j + 1 by omega)⟩

theorem truncation_commutes_with_map {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) {j : ℕ} (hj : j ≤ a) :
    (truncated_submodule G j).map (matrix_inclusion_left κ a b) = truncated_submodule (G.map (matrix_inclusion_left κ a b)) j := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ?_
  rw [matrix_inclusion_left, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff, truncation_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [truncation_membership] at hx
    exact ⟨⟨x, hx.1, rfl⟩, fun p hp => hx.2 (Fin.castAdd b p.1, p.2) hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, truncation_membership.2 ⟨hx, fun p hp => ?_⟩, rfl⟩
    have hpa : (p.1 : ℕ) < a := lt_of_lt_of_le hp hj
    have e : (Fin.castAdd b (⟨p.1, hpa⟩ : Fin a), p.2) = p := Prod.ext (Fin.ext rfl) rfl
    rw [← e]
    exact h0 (⟨p.1, hpa⟩, p.2) hp

theorem slice_map_commute {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) (i : ℕ) :
    (truncated_submodule G (a + i)).map (matrix_inclusion_right κ a b) = truncated_submodule ((truncated_submodule G a).map (matrix_inclusion_right κ a b)) i := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ?_
  rw [matrix_inclusion_right, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff, truncation_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [truncation_membership] at hx
    refine ⟨⟨x, truncation_membership.2 ⟨hx.1, fun p hp => hx.2 p (by omega)⟩, rfl⟩, fun p hp => ?_⟩
    exact hx.2 (Fin.natAdd a p.1, p.2) (show a + (p.1 : ℕ) < a + i by omega)
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    rw [truncation_membership] at hx
    refine ⟨x, truncation_membership.2 ⟨hx.1, fun p hp => ?_⟩, rfl⟩
    by_cases ha : (p.1 : ℕ) < a
    · exact hx.2 p ha
    · have hlt := p.1.isLt
      have hpb : (p.1 : ℕ) - a < b := by omega
      have e : (Fin.natAdd a (⟨(p.1 : ℕ) - a, hpb⟩ : Fin b), p.2) = p :=
        Prod.ext (Fin.ext (show a + ((p.1 : ℕ) - a) = p.1 by omega)) rfl
      rw [← e]
      exact h0 (⟨(p.1 : ℕ) - a, hpb⟩, p.2) (show (p.1 : ℕ) - a < i by omega)

theorem entropy_bound_via_injection {ι κ' : Type} [Fintype ι] [Fintype κ'] {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S)
    {f : κ' → ι} (hf : Function.Injective f) : d.entropy_adjusted_by_matrix S (entropy_decomposition_determinant.ite_choice ℚ f) ≤ Fintype.card ι * Real.log 2 := by
  classical
  let e : κ' ⊕ {i // i ∉ Set.range f} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he : ∀ s k, e s = f k ↔ s = Sum.inl k := by
    intro s k
    rcases s with k' | ⟨c, hc⟩
    · have h : e (Sum.inl k') = f k' := rfl
      rw [h, hf.eq_iff]
      constructor
      · rintro rfl
        rfl
      · intro h'
        exact Sum.inl_injective h'
    · have h : e (Sum.inr ⟨c, hc⟩) = c := rfl
      rw [h]
      exact ⟨fun h' => (hc ⟨k, h'.symm⟩).elim, fun h' => nomatch h'⟩
  have h_matrix_def_2 : (entropy_decomposition_determinant.ite_choice ℚ f).submatrix (Equiv.refl κ').symm e.symm.symm =
      matrix_map_int_to_ring ℚ (left_inclusion_matrix κ' {i // i ∉ Set.range f}) := by
    ext k s
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, entropy_decomposition_determinant.ite_choice,
      matrix_map_int_to_ring, Matrix.map_apply, left_inclusion_matrix]
    by_cases h : s = Sum.inl k
    · have h' : e s = f k := (he s k).2 h
      subst h
      simp [h']
    · have h' : ¬ e s = f k := fun h' => h ((he s k).1 h')
      simp [h, h']
  have h1 := d.index_relabeling_invariance_height_and_prime_bounds e.symm (Equiv.refl κ') hS (entropy_decomposition_determinant.ite_choice ℚ f)
  rw [h_matrix_def_2, d.height_coe_integer_matrix (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (equivalence_permutation_matrix ℚ e.symm) hS)] at h1
  rw [← h1]
  have h2 := integer_matrix_height_bounds.degree_identity_matrix_bound d (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (equivalence_permutation_matrix ℚ e.symm) hS)
  rwa [Fintype.card_congr e] at h2

theorem entropy_split_decomposition {a b : ℕ} {G : A.M.Sub (Fin (a + b) × κ)} (hG : A.sub_module_closure_inductive G) :
    column_weight_sum d G = d.entropy_adjusted_by_matrix G (matrix_inclusion_left κ a b) + column_weight_sum d (G.map (matrix_inclusion_left κ a b)) +
      d.entropy_adjusted_by_matrix (truncated_submodule G a) (matrix_inclusion_right κ a b) + column_weight_sum d ((truncated_submodule G a).map (matrix_inclusion_right κ a b)) := by
  have hw := truncation_preserves_property_matrix_truncation_and_entropy hG
  have h1 : ∀ j : Fin a, d.entropy_adjusted_by_matrix (truncated_submodule G (Fin.castAdd b j : ℕ)) (single_column_matrix (κ := κ) (Fin.castAdd b j)) =
      d.entropy_adjusted_by_matrix (truncated_submodule G j) (matrix_inclusion_left κ a b) - d.entropy_adjusted_by_matrix (truncated_submodule G ((j : ℕ) + 1)) (matrix_inclusion_left κ a b) +
        d.entropy_adjusted_by_matrix (truncated_submodule (G.map (matrix_inclusion_left κ a b)) j) (single_column_matrix (κ := κ) j) := by
    intro j
    have hm : single_column_matrix (κ := κ) (Fin.castAdd b j) = single_column_matrix (κ := κ) j * matrix_inclusion_left κ a b := by
      rw [row_selector_eq, row_selector_eq, matrix_inclusion_left, entropy_decomposition_determinant.diagonal_matrix_mul]
      rfl
    have hk := truncation_step_intersection G (Fin.castAdd b j)
    simp only [Fin.val_castAdd] at hk ⊢
    have := d.matrix_product_height_identity (hw j) (single_column_matrix (κ := κ) j) (matrix_inclusion_left κ a b)
    rw [← hm, hk, truncation_commutes_with_map G j.isLt.le] at this
    linarith
  have h2 : ∀ i : Fin b, d.entropy_adjusted_by_matrix (truncated_submodule G (Fin.natAdd a i : ℕ)) (single_column_matrix (κ := κ) (Fin.natAdd a i)) =
      d.entropy_adjusted_by_matrix (truncated_submodule G (a + i)) (matrix_inclusion_right κ a b) - d.entropy_adjusted_by_matrix (truncated_submodule G (a + i + 1)) (matrix_inclusion_right κ a b) +
        d.entropy_adjusted_by_matrix (truncated_submodule ((truncated_submodule G a).map (matrix_inclusion_right κ a b)) i) (single_column_matrix (κ := κ) i) := by
    intro i
    have hm : single_column_matrix (κ := κ) (Fin.natAdd a i) = single_column_matrix (κ := κ) i * matrix_inclusion_right κ a b := by
      rw [row_selector_eq, row_selector_eq, matrix_inclusion_right, entropy_decomposition_determinant.diagonal_matrix_mul]
      rfl
    have hk := truncation_step_intersection G (Fin.natAdd a i)
    simp only [Fin.val_natAdd] at hk ⊢
    have := d.matrix_product_height_identity (hw (a + i)) (single_column_matrix (κ := κ) i) (matrix_inclusion_right κ a b)
    rw [← hm, hk, slice_map_commute G (i : ℕ)] at this
    linarith
  have t1 : ∑ j : Fin a, (d.entropy_adjusted_by_matrix (truncated_submodule G j) (matrix_inclusion_left κ a b) -
      d.entropy_adjusted_by_matrix (truncated_submodule G ((j : ℕ) + 1)) (matrix_inclusion_left κ a b)) = d.entropy_adjusted_by_matrix G (matrix_inclusion_left κ a b) := by
    have hu : ∑ j : Fin a, (d.entropy_adjusted_by_matrix (truncated_submodule G j) (matrix_inclusion_left κ a b) -
        d.entropy_adjusted_by_matrix (truncated_submodule G ((j : ℕ) + 1)) (matrix_inclusion_left κ a b)) = ∑ j ∈ Finset.range a,
          (d.entropy_adjusted_by_matrix (truncated_submodule G j) (matrix_inclusion_left κ a b) - d.entropy_adjusted_by_matrix (truncated_submodule G (j + 1)) (matrix_inclusion_left κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun j => d.entropy_adjusted_by_matrix (truncated_submodule G j) (matrix_inclusion_left κ a b) -
        d.entropy_adjusted_by_matrix (truncated_submodule G (j + 1)) (matrix_inclusion_left κ a b)) a
    have h0 : d.entropy_adjusted_by_matrix (truncated_submodule G a) (matrix_inclusion_left κ a b) = 0 :=
      d.height_trivial_submodule_zero (hw a) (by rw [truncation_commutes_with_map G le_rfl, truncation_full_gives_bot])
    rw [hu, Finset.sum_range_sub', truncation_zero_identity, h0, sub_zero]
  have t2 : ∑ i : Fin b, (d.entropy_adjusted_by_matrix (truncated_submodule G (a + i)) (matrix_inclusion_right κ a b) -
      d.entropy_adjusted_by_matrix (truncated_submodule G (a + i + 1)) (matrix_inclusion_right κ a b)) = d.entropy_adjusted_by_matrix (truncated_submodule G a) (matrix_inclusion_right κ a b) := by
    have hu : ∑ i : Fin b, (d.entropy_adjusted_by_matrix (truncated_submodule G (a + i)) (matrix_inclusion_right κ a b) -
        d.entropy_adjusted_by_matrix (truncated_submodule G (a + i + 1)) (matrix_inclusion_right κ a b)) = ∑ i ∈ Finset.range b,
          (d.entropy_adjusted_by_matrix (truncated_submodule G (a + i)) (matrix_inclusion_right κ a b) - d.entropy_adjusted_by_matrix (truncated_submodule G (a + i + 1)) (matrix_inclusion_right κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun i => d.entropy_adjusted_by_matrix (truncated_submodule G (a + i)) (matrix_inclusion_right κ a b) -
        d.entropy_adjusted_by_matrix (truncated_submodule G (a + i + 1)) (matrix_inclusion_right κ a b)) b
    have hs : ∑ i ∈ Finset.range b, (d.entropy_adjusted_by_matrix (truncated_submodule G (a + i)) (matrix_inclusion_right κ a b) -
        d.entropy_adjusted_by_matrix (truncated_submodule G (a + i + 1)) (matrix_inclusion_right κ a b)) =
          d.entropy_adjusted_by_matrix (truncated_submodule G a) (matrix_inclusion_right κ a b) - d.entropy_adjusted_by_matrix (truncated_submodule G (a + b)) (matrix_inclusion_right κ a b) :=
      Finset.sum_range_sub' (fun i => d.entropy_adjusted_by_matrix (truncated_submodule G (a + i)) (matrix_inclusion_right κ a b)) b
    have h0 : d.entropy_adjusted_by_matrix (truncated_submodule G (a + b)) (matrix_inclusion_right κ a b) = 0 := by
      rw [truncation_full_gives_bot]
      exact d.height_trivial_submodule_zero matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 _)
    rw [hu, hs, h0, sub_zero]
  unfold column_weight_sum
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_add_distrib]
  linarith

theorem entropy_log_upper_bound : ∀ (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.sub_module_closure_inductive G →
    column_weight_sum d G ≤ 2 * Real.log 2 * m * Fintype.card κ * (Nat.clog 2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hG
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [column_weight_sum]
    · have h := entropy_bound_via_injection d (truncation_preserves_property_matrix_truncation_and_entropy          hG ((0 : Fin 1) : ℕ)) (f := fun k : κ => ((0 : Fin 1), k))
        (fun k k' h => (Prod.ext_iff.1 h).2)
      have hc : (Fintype.card (Fin 1 × κ) : ℝ) = Fintype.card κ := by simp
      rw [hc, ← row_selector_eq] at h
      simp only [column_weight_sum, Fin.sum_univ_one, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, zero_add,
        mul_one]
      nlinarith
  · obtain ⟨a, b, rfl, hba, ha, hb, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ : ∃ a b, m = a + b ∧ b ≤ a ∧ a < m ∧ b < m ∧
        Nat.clog 2 m = Nat.clog 2 a + 1 :=
      ⟨(m + 1) / 2, m - (m + 1) / 2, by omega, by omega, by omega, by omega,
        by rw [Nat.clog_of_one_lt (by norm_num) (by omega)]; congr 2⟩
    have h_alg_map_in_e : ∀ n : ℕ, (Fintype.card (Fin n × κ) : ℝ) = n * Fintype.card κ := fun n => by
      simp [Fintype.card_prod]
    have hP : d.entropy_adjusted_by_matrix G (matrix_inclusion_left κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := entropy_bound_via_injection d hG (f := fun p : Fin a × κ => (Fin.castAdd b p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_alg_map_in_e] at this
    have hQ : d.entropy_adjusted_by_matrix (truncated_submodule G a) (matrix_inclusion_right κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := entropy_bound_via_injection d (truncation_preserves_property_matrix_truncation_and_entropy hG a) (f := fun p : Fin b × κ => (Fin.natAdd a p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_alg_map_in_e] at this
    have h1 := ih a ha (G.map (matrix_inclusion_left κ a b)) (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ hG)
    have h2 := ih b hb ((truncated_submodule G a).map (matrix_inclusion_right κ a b)) (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ (truncation_preserves_property_matrix_truncation_and_entropy hG a))
    have h_clog_le : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast Nat.clog_mono_right _ hba
    have hmono : 2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 b : ℝ) + 1) ≤
        2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 a : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)) hK)
    rw [entropy_split_decomposition d hG, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    push_cast at hP hQ ⊢
    linarith

end matrix_truncation_and_entropy

theorem entropy_degree_torus_identity {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.sub_module_closure_inductive G) :
    column_weight_sum d G = d.deg G - ∑ j : Fin m, d.deg ((truncated_submodule G j).map (single_column_matrix (κ := κ) j) : A.M.Sub κ) +
      ∑ j : Fin m, tor d (truncated_submodule G j) (single_column_matrix (κ := κ) j) := by
  have hk : ∀ j : Fin m, tor d (truncated_submodule G j) (single_column_matrix (κ := κ) j) =
      d.entropy_adjusted_by_matrix (truncated_submodule G j) (single_column_matrix (κ := κ) j) - d.deg (truncated_submodule G j) +
        d.deg (truncated_submodule G ((j : ℕ) + 1)) + d.deg ((truncated_submodule G j).map (single_column_matrix (κ := κ) j) : A.M.Sub κ) := by
    intro j
    unfold tor
    rw [matrix_truncation_and_entropy.truncation_step_intersection]
  have telescoping_valuation_bound : ∑ j : Fin m, (d.deg (truncated_submodule G j) - d.deg (truncated_submodule G ((j : ℕ) + 1))) = d.deg G := by
    have hu : ∑ j : Fin m, (d.deg (truncated_submodule G j) - d.deg (truncated_submodule G ((j : ℕ) + 1))) =
        ∑ j ∈ Finset.range m, (d.deg (truncated_submodule G j) - d.deg (truncated_submodule G (j + 1))) :=
      Fin.sum_univ_eq_sum_range (fun j => d.deg (truncated_submodule G j) - d.deg (truncated_submodule G (j + 1))) m
    rw [hu, Finset.sum_range_sub', matrix_truncation_and_entropy.truncation_zero_identity, matrix_truncation_and_entropy.truncation_full_gives_bot, d.degree_bot_eq_zero_height_and_prime_bounds_2, sub_zero]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at telescoping_valuation_bound ⊢
  unfold column_weight_sum
  linarith

theorem entropy_uniform_constant_bound : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.sub_module_closure_inductive G →
      column_weight_sum d G ≤ C * m * Fintype.card κ * (Nat.clog 2 m + 1) :=
  ⟨2 * Real.log 2, fun _ d _ _ _ m G hG => matrix_truncation_and_entropy.entropy_log_upper_bound d m G hG⟩

end spectral_character_approximation.arithmetic_geometry_heights
