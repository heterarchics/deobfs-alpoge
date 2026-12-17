import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open root_continuation_monodromy

private lemma interval_index_monotone {a : ℕ → ℝ} (ha : StrictMono a) {x x' : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x' ∈ Ioo (a c') (a (c' + 1))) (h : x ≤ x') : c ≤ c' := by
  by_contra hc
  have : a (c' + 1) ≤ a c := ha.monotone (by omega)
  linarith [hx.1, hx'.2]

private lemma interval_index_unique_root_continuity_and_factorization {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x ∈ Ioo (a c') (a (c' + 1))) : c = c' :=
  le_antisymm (interval_index_monotone ha hx hx' le_rfl) (interval_index_monotone ha hx' hx le_rfl)

private lemma exists_column_assignment {D L : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (y : Fin D → ℂ)
    (hy : Monotone fun p => (y p).re) (h : ∀ p, ∃ t < L, (y p).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ col, monotone_column_assignment y L a col := by
  choose col hcol hmem using h
  exact ⟨col, fun p q hpq => interval_index_monotone ha (hmem p) (hmem q) (hy hpq), fun p => ⟨hcol p, hmem p⟩⟩

private lemma column_assignment_unique {D : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) {y : Fin D → ℂ} {col col' : Fin D → ℕ}
    (h : ∀ p, (y p).re ∈ Ioo (a (col p)) (a (col p + 1))) (h' : ∀ p, (y p).re ∈ Ioo (a (col' p)) (a (col' p + 1))) :
    col = col' :=
  funext fun p => interval_index_unique_root_continuity_and_factorization ha (h p) (h' p)

private lemma real_part_monotone_of_y {D : ℕ} (R : braid_monodromy_data D) (b : finite_dg_structure D) : Monotone fun p => (R.y b p).re := by
  intro p q hpq
  rcases hpq.lt_or_eq with h | h
  · have := R.sorted b h
    rcases Prod.Lex.lt_iff.1 this with h₁ | ⟨h₁, -⟩
    · exact h₁.le
    · exact h₁.le
  · rw [h]

theorem main_theorem_cond_a_implies_l : cond_a_implies_l := by
  intro forall_transfer k d n Q u₀ L a β h_k_g_snd
  obtain ⟨h_special_eigenvector, existence_special_eigenvector⟩ := h_k_g_snd
  obtain ⟨ha, hβ, -⟩ := id h_special_eigenvector
  choose tm htm h_beta_in_span using existence_special_eigenvector
  obtain ⟨-, O₁, h_gaussian_2, h_factorization_11⟩ := forall_transfer.h_prop_e k d Q.tomain_prop_structure u₀.1 L a β h_special_eigenvector
  set O₂ : Set (resolution_configuration_properties k (d + 2) n) := ⋂ i, (fun w : resolution_configuration_properties k (d + 2) n => (w.2 i).1.re) ⁻¹'
    Ioo (a (tm i)) (a (tm i + 1))
  have h_is_open_3 : IsOpen O₂ := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have h_u0_le_u : u₀ ∈ O₂ := mem_iInter.2 fun i => by
    rw [mem_preimage, h_beta_in_span i]; exact hβ _ (htm i)
  refine ⟨Prod.fst ⁻¹' O₁ ∩ O₂, inter_mem (continuous_fst.continuousAt.preimage_mem_nhds h_gaussian_2)
    (h_is_open_3.mem_nhds h_u0_le_u), fun u hu => ?_⟩
  obtain ⟨h_multilinear_3, ⟨-, h_w_multilinear⟩, hc₀⟩ := h_factorization_11 u.def_X hu.1
  have hp_prime_exists : ∀ i, (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a (tm i)) (a (tm i + 1)) := fun i => by
    rw [(Q.point u i).1]; exact mem_iInter.1 hu.2 i
  refine ⟨exists_column_assignment ha _ (real_part_monotone_of_y _ _) fun p => ?_, fun col ⟨hmono, hcol⟩ => ?_⟩
  · by_cases hp : p ∈ range (Q.j u)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨h_multilinear_3 i, (h_w_multilinear i).1, ?_⟩
      rw [Q.branch]; exact (h_w_multilinear i).2
    · obtain ⟨i, rfl⟩ := (Q.cover u p).1 hp
      exact ⟨tm i, htm i, hp_prime_exists i⟩
  have hj : coordinate_interval_assignment Q.R u.def_X L a (col ∘ Q.j u) :=
    ⟨hmono.comp (Q.j u).monotone, fun i => ⟨(hcol _).1, by
      have := (hcol (Q.j u i)).2; rwa [Q.branch] at this⟩⟩
  have heq : col ∘ Q.j u = h_multilinear_3 := column_assignment_unique ha (fun i => hj.2 i |>.2) fun i => (h_w_multilinear i).2
  refine ⟨hj, fun i => ?_, fun t ht => ?_⟩
  · rw [interval_index_unique_root_continuity_and_factorization ha (hcol _).2 (hp_prime_exists i)]; exact (h_beta_in_span i).symm
  · have := (hc₀ t ht).2.2
    rw [this]
    simp only [← heq, Function.comp_apply]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
