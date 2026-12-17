module

public import Proofs.filtration_error_terms

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

theorem convex_combination_componentwise (F : E.filtration_data_diophantine_approximation_main_10) {k ceil_t_pow : ℕ} (hk : k < F.r) (degree_le_x : ceil_t_pow = k ∨ ceil_t_pow = k + 1) :
    matrix_patch F ceil_t_pow = span_of_finset_pairwise Finset.univ fun α : Option (Spec k F.S.r ⊕ Unit) =>
      E.ℛ.sieve_map_definition (F.e (u0_lower_bound k F.S.r α)) (F.S.N (u0_lower_bound k F.S.r α)) (select_prime_by_index F ceil_t_pow (u0_lower_bound k F.S.r α)) := by
  classical
  have hR : F.S.r = F.r := F.r_eq
  have h_k_le_d : k < F.S.r := by omega
  have k_le_k_prime : ceil_t_pow ≤ F.S.r := by rcases degree_le_x with rfl | rfl <;> omega
  let g : ℕ → E.w.W.M.F := fun n => E.ℛ.sieve_map_definition (F.e n) (F.S.N n) (select_prime_by_index F ceil_t_pow n)
  let u : Fin (F.S.r + 1) → E.w.W.M.F := fun n => g n
  let idx : Fin ceil_t_pow ⊕ Fin (F.S.r + 1 - ceil_t_pow) → ℕ := fun α =>
    Sum.elim (fun i : Fin ceil_t_pow => (i : ℕ)) (fun i : Fin (F.S.r + 1 - ceil_t_pow) => ceil_t_pow + (i : ℕ)) α
  let Γ : Fin ceil_t_pow ⊕ Fin (F.S.r + 1 - ceil_t_pow) → Type := fun α => vec_mod_q E.w.D (F.S.N (idx α))
  let Z : ∀ α, product_finite_type → Γ α := fun α => select_prime_by_index F ceil_t_pow (idx α)
  have hU := F.X.measurable_split_coordinates ceil_t_pow k_le_k_prime
  have h1 := independent_family_measure.indep_equiv_map hU (Equiv.prodAssoc _ _ _).symm
  have h2 := independent_family_measure.indep_fst h1
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω := by
    have h3 := independent_family_measure.indep_equiv_map h2 (Equiv.sumPiEquivProdPi Γ).symm
    convert h3 using 2 with ω
    funext α
    rcases α with i | i
    · have hi : (i : ℕ) < ceil_t_pow := i.isLt
      show select_prime_by_index F ceil_t_pow (i : ℕ) ω = F.X.X' (i : ℕ) ω
      simp [select_prime_by_index, hi]
    · have hi : ¬ ceil_t_pow + (i : ℕ) < ceil_t_pow := by omega
      show select_prime_by_index F ceil_t_pow (ceil_t_pow + (i : ℕ)) ω = F.X.X (ceil_t_pow + (i : ℕ)) ω
      simp [select_prime_by_index, hi]
  obtain ⟨h_mem_z, h_char_eval⟩ := indep_pi_iff.mp one_point_weighted_sum_probabilistic_independence_bounds
  have hidx : ∀ α, idx α ≤ F.S.r := by
    intro α; rcases α with i | i
    · have := i.isLt; show (i : ℕ) ≤ F.S.r; omega
    · have := i.isLt; show ceil_t_pow + (i : ℕ) ≤ F.S.r; omega
  have existence_special_eigenvector : ∀ α, is_nonpositive_on_special_set (g (idx α)) ∧ stabilizer_of_coloring (Z α) (g (idx α)) := by
    intro α
    have ht : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e (idx α)) :=
      ⟨le_trans F.m_ge_one F.m_leq_D_n, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_error_term_satisfies_bounded_automorphism_family F (idx α)⟩
    have ha : spectral_character_approximation.is_admissible_packing E.w E.sc F.m' (F.S.N (idx α)) := F.adm _ (by have := hidx α; omega)
    exact ⟨E.ℛ.apply_satisfies (Z α) ht ha (h_mem_z α), E.ℛ.fix (Z α) ht ha (h_mem_z α)⟩
  have : E.w.W.IsDense := E.w.toExt.is_dense_field_ext
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family h_char_eval existence_special_eigenvector
  have hu : ∀ n, u n ∈ K := by
    intro n
    by_cases hn : (n : ℕ) < ceil_t_pow
    · exact hmem (.inl ⟨n, hn⟩)
    · obtain ⟨j, hj⟩ : ∃ j, (n : ℕ) = ceil_t_pow + j := ⟨n - ceil_t_pow, by omega⟩
      have hj' : j < F.S.r + 1 - ceil_t_pow := by have := n.isLt; omega
      have := hmem (.inr ⟨j, hj'⟩)
      simp only [u, hj]
      exact this
  have hF : ∀ t : Finset (Fin (F.S.r + 1)), conditional_lift_independence.independent_family_independent_family_triangular_decomposition t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hcomp : ∀ {ι : Type} [DecidableEq ι] (e : ι → Fin (F.S.r + 1)) (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → span_of_finset_pairwise s (fun i => u (e i)) = span_of_finset_pairwise (s.image e) u := by
    intro ι _ e s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro he
      have hF' : conditional_lift_independence.independent_family_independent_family_triangular_decomposition (insert a s) (fun i => u (e i)) := ⟨K, hK, fun i _ => hu _⟩
      have coroot_commutes_with_other_e : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
      have h_remainder_6 : e a ∉ s.image e := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j hj h_val_lt_one_2
        exact ha ((he j (by simp [hj]) a (by simp) h_val_lt_one_2) ▸ hj)
      rw [hF'.finprod_insert ha, Finset.image_insert, (hF _).finprod_insert h_remainder_6, ih coroot_commutes_with_other_e]
  have hL : matrix_patch F ceil_t_pow = span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => u j.castSucc := rfl
  have hcs : ∀ i ∈ (Finset.univ : Finset (Fin F.S.r)), ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      Fin.castSucc i = Fin.castSucc j → i = j := fun i _ j _ h => Fin.castSucc_injective _ h
  have cast_succ_image_eq : (Finset.univ : Finset (Fin F.S.r)).image Fin.castSucc = Finset.univ.erase (Fin.last F.S.r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
    · intro h; exact ⟨n.castPred h, Fin.castSucc_castPred n h⟩
  have hlast : u (Fin.last F.S.r) = 0 := by
    show E.ℛ.sieve_map_definition (F.e F.S.r) (F.S.N F.S.r) (select_prime_by_index F ceil_t_pow F.S.r) = 0
    rw [error_term_vanishes_beyond_rank F (by omega)]
    exact E.ℛ.zero _ _
  have h_annulus_bound : span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise (Finset.univ.erase (Fin.last F.S.r)) u := by
    rw [(hF _).erase (Finset.mem_univ (Fin.last F.S.r)), hlast, midpoint_zero_left]
  let index_fn : Option (Spec k F.S.r ⊕ Unit) → Fin (F.S.r + 1) := fun α =>
    ⟨u0_lower_bound k F.S.r α, by have := spec_index_bounded_by_r F hk α; omega⟩
  have p_injective : ∀ a ∈ (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))), ∀ b ∈ Finset.univ,
      index_fn a = index_fn b → a = b := by
    intro a _ b _ hab
    have h : u0_lower_bound k F.S.r a = u0_lower_bound k F.S.r b := congrArg Fin.val hab
    rcases a with _ | ((i | i) | ⟨⟩) <;> rcases b with _ | ((j | j) | ⟨⟩) <;> simp only [u0_lower_bound] at h <;>
      (try have := i.isLt) <;> (try have := j.isLt) <;>
      first | rfl | omega | (congr 2; congr 1; exact Fin.ext (by omega))
  have h_image_univ : (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))).image index_fn = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hn := n.isLt
    rcases lt_trichotomy (n : ℕ) k with h | h | h
    · exact ⟨some (.inl (.inl ⟨n, h⟩)), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext (by simp [index_fn, u0_lower_bound, h])⟩
    · by_cases h1 : (n : ℕ) = k + 1
      · exact ⟨some (.inr ()), Fin.ext (by simp [index_fn, u0_lower_bound, h1])⟩
      · exact ⟨some (.inl (.inr ⟨n - k - 2, by omega⟩)), Fin.ext (by simp [index_fn, u0_lower_bound]; omega)⟩
  show matrix_patch F ceil_t_pow = span_of_finset_pairwise Finset.univ fun α => u (index_fn α)
  rw [hcomp index_fn Finset.univ p_injective, h_image_univ, hL, hcomp Fin.castSucc Finset.univ hcs, cast_succ_image_eq, ← h_annulus_bound]

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting

end
