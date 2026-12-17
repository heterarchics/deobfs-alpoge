module

public import Proofs.sorted_enumeration_properties

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset Nat_index_type} {j : ℕ} {L : ℝ}

def fiber_equiv_of_constant_function (x : κ → path_2 Nat_index_type) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) : setoid_family_abbrev κ E (evaluation_continuity_factorization I j)
  | none => ⊥
  | some q => Setoid.ker (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (x q.1 q.2))

def product_relation_with_fiber (R : setoid_family_abbrev κ E Ω) (x' : path_2 Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) : setoid_family_abbrev κ E (Ω × evaluation_continuity_factorization I j) := fun q =>
  (R q).prod (fiber_equiv_of_constant_function (fun _ => x') I E j q)

theorem product_relation_iff_embedding_scheme_construction_2 {R : setoid_family_abbrev κ E Ω} {x' : path_2 Nat_index_type} {q} {a b : Ω × evaluation_continuity_factorization I j} :
    product_relation_with_fiber R x' I j q a b ↔ R q a.1 b.1 ∧ fiber_equiv_of_constant_function (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem cardinality_log_bound_embedding_scheme_construction (hj : #I ≤ j) : relation_module I j * eval_option_pl_u j ^ 2 ≤ 2 * Real.log (Fintype.card (additive_characteroid_structure I)) := by
  have := evaluation_continuity_factorization.tower_morphism_exists hj
  have h1 : Fintype.card (evaluation_continuity_factorization I j) ≤ Fintype.card (additive_characteroid_structure I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : evaluation_continuity_factorization I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : relation_module I j ≤ 2 ^ j * Real.log (Fintype.card (additive_characteroid_structure I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [eval_option_pl_u, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : path_2 Nat_index_type}

theorem exists_dyadic_partition_with_log_limit (he : step_finite_decomposition E n e) (hx : x'.chain_of_boxes) (hE : eventually_constant_on_set x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : evaluation_continuity_factorization I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', fiber_equiv_of_constant_function (fun _ => x') I E j q ω ω' ↔
        ∀ k, extract_energy_or_flag q ∈ le_subsingleton E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * eval_option_pl_u j / 2 * Real.log (N k) = scaled_entropy_integral x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → tree_node_tree_pullback_submodule Nat_index_type := Fin.snoc (α := fun _ => tree_node_tree_pullback_submodule Nat_index_type) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have monotone_y : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ submodule_family_from_aux I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := chain_factorization hj Y monotone_y h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (inl_mem_le_subsingleton _))⟩
    · obtain ⟨α, rfl⟩ := he.sup_det_attained ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inr_mem_le_subsingleton_iff (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => entropy_of_partition (Y m) I j) (by rw [hl, top_is_zero_indexed_norm_entropy_fiber])
    rw [partition_formula hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem growth_data_sorting_network_permutation_bounds.exists_gamma_bounded_shift (C : growth_data_sorting_network_permutation_bounds ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : setoid_family_abbrev κ E Ω)
    (hC : g_function_property C.φ j L) (he : step_finite_decomposition E n e) (hL : 0 < L) (hx : x'.chain_of_boxes) (hE : eventually_constant_on_set x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.evaluated_function (product_relation_with_fiber R x' I j) β = C.evaluated_function R fun i => β i + γ) ∧ L * relation_module I j + scaled_entropy_integral x' I j ≤ γ ∧
      γ ≤ L * relation_module I j + scaled_entropy_integral x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (additive_characteroid_structure I)) / L := by
  have := evaluation_continuity_factorization.tower_morphism_exists hj
  obtain ⟨N, fr, hfr, hA⟩ := exists_dyadic_partition_with_log_limit (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have nonvanishing_log_representation (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : relation_module I j = ∑ k, Real.log (N k) := by
    rw [relation_module, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (le_subsingleton E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.relation_val_equiv_eq (R' := fun q => (product_relation_with_fiber R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.relation_val_product_fibers R N hN _ (fun _ => inl_mem_le_subsingleton _) (fun q a b => product_relation_iff_embedding_scheme_construction_2.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.g_singleton_bounds he hL k).1 (nonvanishing_log_representation k)]
  · have h1 : ∑ k, C.φ.g (le_subsingleton E (e k)) * Real.log (N k) ≤
        L * relation_module I j + scaled_entropy_integral x' I j + (e (Fin.last n) * eval_option_pl_u j) ^ 2 / (4 * L) * relation_module I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.g_singleton_bounds he hL k).2 (nonvanishing_log_representation k)]
    have h2 := mul_le_mul_of_nonneg_left (cardinality_log_bound_embedding_scheme_construction hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (additive_characteroid_structure I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (additive_characteroid_structure I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (additive_characteroid_structure I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * eval_option_pl_u j) ^ 2 / (4 * L) * relation_module I j =
        e (Fin.last n) ^ 2 / (4 * L) * (relation_module I j * eval_option_pl_u j ^ 2) := by ring
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
