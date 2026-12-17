module
public import Proofs.weierstrass_galois_data
import Proofs.gauss_sum_root_unity
import Proofs.sl2_algebraic_j_invariant
import Proofs.galois_embedding_extension
import Proofs.weierstrass_torsion_point
import Proofs.alg_closed_field_iso

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem exists_number_field_extension_j_invariant_torsion {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (hΔ : W.Δ ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (WeierstrassCurveGaloisData W p L) := by
  classical
  choose τ₀ e₀ hj he hr hw using fun σ : F →+* ℂ => weierstrass_torsion_point W hΔ σ p
  have h_j_invariant_algebraic : ∀ σ : F →+* ℂ, IsAlgebraic ℚ (modular_j_invariant_ratio (τ₀ σ)) := fun σ => by
    rw [hj σ]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (W.c₄ ^ 3 / W.Δ)).algHom σ.toRatAlgHom
  let s : Finset ℂ := insert (std_add_char_zmod p) (Finset.univ.image
    fun x : (F →+* ℂ) × Fin 3 × (Fin 2 → ZMod p) => scaled_weierstrass_triple x.2.1 p x.2.2 (τ₀ x.1))
  have hs : ∀ x ∈ s, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact is_algebraic_j_invariant_torsion
    · obtain ⟨⟨σ, k, v⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact is_algebraic_of_is_algebraic_j_invariant k v (h_j_invariant_algebraic σ)
  obtain ⟨L, _, _, h_extra_58, ι, a₀, -, hsL⟩ :=
    galois_embedding_extension F (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom s hs
  obtain ⟨ζ, hζ⟩ := RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_self _ _))
  have hξ : ∀ (σ : F →+* ℂ) (k : Fin 3) (v : Fin 2 → ZMod p), ∃ x : L, ι x = scaled_weierstrass_triple k p v (τ₀ σ) :=
    fun σ k v => RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(σ, k, v), Finset.mem_univ _, rfl⟩)))
  choose ξ hξ using hξ
  have hinv : ∀ a : F →+* L, ι (a (W.c₄ ^ 3 / W.Δ)) = modular_j_invariant_ratio (τ₀ (ι.comp a)) := fun a => (hj (ι.comp a)).symm
  have hconj : ∀ (t : L ≃ₐ[ℚ] L) (a : F →+* L), ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (t x)) ∧
        conj_condition σ (τ₀ (ι.comp a)) (τ₀ (ι.comp ((t : L →+* L).comp a))) S := by
    intro t a
    obtain ⟨σ, hσ⟩ := exists_ring_equiv_conjugating_embeddings ι (ι.comp (t : L →+* L))
    have h : σ (modular_j_invariant_ratio (τ₀ (ι.comp a))) = modular_j_invariant_ratio (τ₀ (ι.comp ((t : L →+* L).comp a))) := by
      rw [← hinv, ← hinv, hσ]
      rfl
    obtain ⟨S, hS⟩ := galois_implies_matrix_relation_existence (p := p) σ _ _ h
    exact ⟨S, σ, hσ, hS⟩
  choose S σ hσ hS using hconj
  exact ⟨L, inferInstance, inferInstance, ⟨{
    ι := ι
    ζ := ζ
    τ := fun a => τ₀ (ι.comp a)
    ξ := fun a => ξ (ι.comp a)
    S := S
    exists_galois_extension_containing_all_shift_preimages := h_extra_58
    embeds := ⟨a₀⟩
    root := hζ
    invariant := hinv
    eq_scaled_weierstrass := fun a k v => hξ _ k v
    basis := fun a => ⟨e₀ (ι.comp a), he _, hr _, hw _⟩
    conj := fun t a => ⟨σ t a, hσ t a, hS t a⟩ }⟩⟩

end valuation_height_bounds_4.entropy_structure
