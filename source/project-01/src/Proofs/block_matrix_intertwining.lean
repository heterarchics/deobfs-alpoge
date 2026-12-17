import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.good_intermediate_field
open Matrix
open Fintype (card)
open matrix_quadratic_form_bounds (weight_data)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem wt_sum_additivity {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : weight_data c Q w) (h' : weight_data c Q' w') : weight_data c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
  obtain ⟨s, p, e, q⟩ := h
  obtain ⟨s', p', e', q'⟩ := h'
  refine ⟨s.fromBlocks (by simp) s', ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i) (j | j)
    · simpa using e i j
    · simpa using (p i).le
    · simpa using (p' i).le
    · simpa using e' i j
  · intro m
    have hm := q (m ∘ Sum.inl)
    have hm' := q' (m ∘ Sum.inr)
    have key : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      simp only [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
        add_zero, zero_add, Function.comp_apply]
    rw [key, Fintype.sum_sum_type, mul_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hm hm'

theorem block_intertwining_21 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem offdiag_intertwining {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : graded_system Γ ι} {L' : graded_system Γ κ} {Δ : Subgroup Γ}

theorem map_21_block_commutes {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : integer_matrix_cocycle R b.toBlocks₂₁ = (integer_matrix_cocycle R b).toBlocks₂₁ := by
  ext; rfl

theorem map_offdiag_block {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    integer_matrix_cocycle R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (integer_matrix_cocycle R a) 0 := by
  simp [integer_matrix_cocycle, fromBlocks_map]

theorem block_hom_to_blocks21 {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.G_sum L') (L.G_sum L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [map_21_block_commutes]; exact block_intertwining_21 (integer_matrix_cocycle ℝ b) hb.1
  · rw [map_21_block_commutes]; exact block_intertwining_21 (integer_matrix_cocycle modular_family_torsion b) (hb.2 s hs)

theorem offdiag_block_to_hom {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.G_sum L') (L.G_sum L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [map_offdiag_block]; exact offdiag_intertwining (integer_matrix_cocycle ℝ a) ha.1
  · rw [map_offdiag_block]; exact offdiag_intertwining (integer_matrix_cocycle modular_family_torsion a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem dual_map_finite_sum (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.G_sum L').jᵀ * integer_matrix_cocycle ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * integer_matrix_cocycle ℝ E) 0 0 (L'.jᵀ * integer_matrix_cocycle ℝ E') := by
  simp [graded_system.G_sum, integer_matrix_cocycle, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end complex_torus_lattice.P.good_intermediate_field

open complex_torus_lattice Matrix in
theorem complex_torus_lattice.P.bounded_cover_monotone (h_elliptic_torsion : complex_torus_lattice.elliptic_torsion_conjecture) (ext_degree_bound : complex_torus_lattice.list_extension_degree_bound) (approx_bound_from_weight : complex_torus_lattice.approximation_bound_from_weight) : complex_torus_lattice.pairwise_projection_bound := by
  unfold pairwise_projection_bound paired_orthogonality
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE h_k_exists_2 hw hw' hP
  have h_trans_4 := (h_elliptic_torsion Γ ι κ L L').2.2.2.2 χ E E' hE h_k_exists_2
  have hA := (ext_degree_bound Γ (ι ⊕ κ) (L.G_sum L') χ _ Δ h_trans_4).1
  have hS := approx_bound_from_weight (ι ⊕ κ) R N c ((L.G_sum L').jᵀ * integer_matrix_cocycle ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.G_sum L') (L.G_sum L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [complex_torus_lattice.P.good_intermediate_field.dual_map_finite_sum]; exact complex_torus_lattice.P.good_intermediate_field.wt_sum_additivity hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem complex_torus_lattice.P.good_intermediate_field.low (hS (complex_torus_lattice.P.good_intermediate_field.offdiag_block_to_hom ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : complex_torus_lattice.P.good_intermediate_field.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨complex_torus_lattice.P.good_intermediate_field.block_hom_to_blocks21 hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
