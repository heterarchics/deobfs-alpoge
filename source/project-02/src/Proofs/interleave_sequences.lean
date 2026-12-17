import Proofs.countable_compactness_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace sequence_interleave
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

def interleave_sequences_transcendental_element_existence {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem interleave_eq_complex_interleave (x y : ℕ → ℂ) : matrix_patch x y = interleave_sequences_transcendental_element_existence x y := rfl

theorem ring_hom_preserves_interleave_val {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : signed_nat_list) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold signed_nat_list.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem interleave_map_distributes {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (interleave_sequences_transcendental_element_existence x y i)) = interleave_sequences_transcendental_element_existence (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold interleave_sequences_transcendental_element_existence; split_ifs <;> rfl

end sequence_interleave
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel sequence_interleave

theorem master_hypothesis_implies_countable_compactness : main_implication_chain_transcendence_main_implications := by
  intro _ drop_prefix_x E hE
  let gen : ℕ → signed_nat_list → MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ := fun i c =>
    c.val (interleave_sequences_transcendental_element_existence (fun j => X (Sum.inl j)) fun j => X (Sum.inr (i, j)))
  let S : ℕ → Set (MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) := fun N => {p | ∃ i ≤ N, ∃ c ∈ E i, p = gen i c}
  have hS : Monotone fun N => Ideal.span (S N) := fun N N' h =>
    Ideal.span_mono fun p ⟨i, hi, c, hc, e⟩ => ⟨i, hi.trans h, c, hc, e⟩
  have hN : ∀ N, Ideal.span (S N) ≠ ⊤ := by
    intro N htop
    obtain ⟨x, hx⟩ := hE N
    let y : ℕ → ℕ → ℂ := fun i => if h : i ≤ N then (hx i h).choose else 0
    let pt : ℕ ⊕ ℕ × ℕ → ℂ := Sum.elim x fun p => y p.1 p.2
    have hle : Ideal.span (S N) ≤ RingHom.ker (aeval pt : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ →ₐ[ℚ] ℂ) := by
      rw [Ideal.span_le]
      rintro p ⟨i, hi, c, hc, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, gen]
      rw [← ring_hom_preserves_interleave_val (aeval (R := ℚ) pt), interleave_map_distributes]
      simp only [aeval_X, Sum.elim_inl, Sum.elim_inr, pt, y, dite_eq_left hi]
      exact (hx i hi).choose_spec c hc
    have h1 := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) ∈ Ideal.span (S N))
    simp at h1
  have hI : Ideal.span (⋃ N, S N) ≠ ⊤ := by
    rw [Ideal.span_iUnion]
    intro h
    have h1 : (1 : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) ∈ ⨆ N, Ideal.span (S N) := h ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_of_directed _ hS.directed_le] at h1
    obtain ⟨N, hN1⟩ := h1
    exact hN N ((Ideal.eq_top_iff_one _).mpr hN1)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
  let _ := Ideal.Quotient.field M
  have : CharZero (MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ ⧸ M) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  let S_k : ℕ ⊕ ℕ × ℕ → MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ ⧸ M := fun j => Ideal.Quotient.mk M (X j)
  obtain ⟨x', hx'⟩ := drop_prefix_x.embed (ℕ ⊕ ℕ × ℕ) _ S_k
  refine ⟨fun j => x' (Sum.inl j), fun i => ⟨fun j => x' (Sum.inr (i, j)), fun c hc => ?_⟩⟩
  let p : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℤ := c.val (interleave_sequences_transcendental_element_existence (fun j => X (Sum.inl j)) fun j => X (Sum.inr (i, j)))
  have e1 : aeval S_k p = Ideal.Quotient.mk M (gen i c) := by
    simp only [p, gen]
    rw [← ring_hom_preserves_interleave_val (aeval (R := ℤ) S_k), ← ring_hom_preserves_interleave_val (Ideal.Quotient.mk M), interleave_map_distributes, interleave_map_distributes]
    simp only [aeval_X, S_k]
  have h1 : aeval S_k p = 0 := by
    rw [e1, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Set.mem_iUnion.mpr ⟨i, i, le_rfl, c, hc, rfl⟩))
  have h2 := (hx' p).mp h1
  simp only [p] at h2
  rw [← ring_hom_preserves_interleave_val (aeval (R := ℤ) x'), interleave_map_distributes] at h2
  simpa only [aeval_X, interleave_eq_complex_interleave] using h2

end bounded_height_framework.algebraic_independence_bounding
