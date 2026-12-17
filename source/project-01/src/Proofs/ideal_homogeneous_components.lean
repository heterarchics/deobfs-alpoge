import Proofs.ideal_saturation_main_2
import Proofs.matrix_rank_homogeneous_det

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ideal_saturation_main_theorems
namespace index_type_option
variable {N : ℕ} {A J : Type} [CommRing A] {G : J → exponential_map_posdef N A}
theorem mem_2 (j : J) : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
section
variable {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k}
theorem gen_specialization_iff : is_pull_family (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := ⟨fun h => ⟨h.1, fun j => h.2 _ (mem_2 j)⟩, fun h => ⟨h.1, fun _ hf =>
  (Ideal.span_le.2 (Set.range_subset_iff.2 h.2) : gen G ≤ RingHom.ker (eval₂Hom φ x)) hf⟩⟩
theorem tangent_space_iff_jacobian_kernel (o : is_pull_family (gen G) φ x) (w : Fin N → k) : w ∈ base_to_add_hom (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun h j => h _ (mem_2 j), fun h f hf => Submodule.span_induction (p := fun f _ => ∑ i, eval₂ φ x (pderiv i f) * w i = 0) ?_ (by simp) ?_ ?_ hf⟩
  · rintro _ ⟨j, rfl⟩
    exact h j
  · intro f g _ _ a b
    simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  · intro c f m a
    simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, o.2 f m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, a, mul_zero]
theorem eval_jacobian_minor_det {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (det_update_col_def G ι κ) = ((Matrix.of fun j i => eval₂ φ x (pderiv i (G j))).submatrix ι κ).det := (eval₂Hom φ x).map_det _
end
section
variable [Fintype J] {d : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (d j))
include h
theorem comp {f : exponential_map_posdef N A} (hf : f ∈ gen G) (k : ℕ) :
    ∃ q : J → exponential_map_posdef N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ homogeneousComponent k f = ∑ j, q j * G j := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  refine ⟨fun j => if d j ≤ k then homogeneousComponent (k - d j) (q j) else 0, fun j => ⟨?_, fun l => if_neg (not_le.2 l)⟩, ?_⟩
  · beta_reduce
    split_ifs
    exacts [homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => poly_norm _ (h j) k
theorem homogeneous_component_mem_gen {f : exponential_map_posdef N A} (hf : f ∈ gen G) (k : ℕ) : homogeneousComponent k f ∈ gen G := by
  obtain ⟨q, -, e⟩ := comp h hf k
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (mem_2 j)
theorem homogeneous_component_mem_saturation {f : exponential_map_posdef N A} (hf : f ∈ saturation_2 (gen G)) (k : ℕ) : homogeneousComponent k f ∈ saturation_2 (gen G) := fun l => by
  obtain ⟨e, he⟩ := hf l
  have := homogeneous_component_mem_gen h he (k + e)
  rw [mul_comm, poly_norm f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_comm] at this
  exact ⟨e, this⟩
end
variable {B : Type} [CommRing B] (ψ : A →+* B)
theorem gen_commutes_with_ring_hom : gen (span_2 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem minor_map_commutes {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) : det_update_col_def (span_2 ψ G) ι κ = map ψ (det_update_col_def G ι κ) := by
  rw [det_update_col_def, det_update_col_def, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map)
theorem gen_comp_equiv {k : Type} [Field k] {φ : B →+* k} {x : Fin N → k} : is_pull_family (gen (span_2 ψ G)) φ x ↔ is_pull_family (gen G) (φ.comp ψ) x := by
  simp only [gen_specialization_iff, span_2, eval₂_map]
theorem regular_sequence_preserved_under_map {c : ℕ} (h : strong_effective_nullstellensatz_c c G) : strong_effective_nullstellensatz_c c (span_2 ψ G) := fun k _ φ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k _ x ((gen_comp_equiv ψ).1 o)
  refine ⟨ι, κ, map ψ u, fun j => (gen_commutes_with_ring_hom (G := G ∘ ι) ψ).ge ?_, by rwa [minor_map_commutes, ← map_mul, eval₂_map]⟩
  have := Ideal.mem_map_of_mem (map (σ := Fin N) ψ) (a j)
  rwa [map_mul] at this
end index_type_option
open index_type_option in
theorem graded_system_axioms_hold : graded_system_axioms := by
  intro N A J _ _ G
  refine ⟨fun k _ φ x => ⟨gen_specialization_iff, fun o => ⟨tangent_space_iff_jacobian_kernel o, fun n w fr => ?_⟩⟩, fun d h => ⟨fun f hf => homogeneous_component_mem_gen h hf, fun f hf => homogeneous_component_mem_saturation h hf, fun f hf k hk => ?_⟩,
    fun d c h ι κ => det_homogeneous_matrix _ fun i j => (h _).pderiv, fun B _ ψ => ⟨gen_commutes_with_ring_hom ψ, fun c => minor_map_commutes ψ, fun c => ⟨fun h k _ φ x o => ?_, regular_sequence_preserved_under_map ψ⟩, ?_⟩⟩
  · have r := rank_in_subset (Matrix.of fun j i => eval₂ φ x (pderiv i (G j))) fr.1 fun v =>
      ((Set.ext_iff.1 fr.2 v).trans (tangent_space_iff_jacobian_kernel o v)).trans funext_iff.symm
    rw [Fintype.card_fin] at r
    have r' := Nat.eq_sub_of_add_eq r
    simp only [eval_jacobian_minor_det]
    exact ⟨by omega, rank_submatrix_det_nonzero _ r', rank_submatrix_det_zero_beyond_rank _ r'⟩
  · have := comp h hf k
    rwa [homogeneousComponent_eq_self hk] at this
  · obtain ⟨ι, κ, a⟩ := h k _ x ((gen_comp_equiv ψ).1 o)
    exact ⟨ι, κ, by rwa [minor_map_commutes, eval₂_map]⟩
  · rintro n d a b ⟨h, s, e, γ, c1, c2⟩
    refine ⟨fun j => (h j).map ψ, regular_sequence_preserved_under_map ψ s, e, fun l S => map ψ (γ l S), fun l S => (c1 l S).map ψ, fun k _ φ x x0 hx => ?_⟩
    have o : is_pull_family (gen (span_2 ψ G)) φ x := ⟨x0, hx⟩
    have o' := (gen_comp_equiv ψ).1 o
    obtain ⟨w, c, li, sp, c0, v⟩ := c2 k (φ.comp ψ) x x0 o'.2
    refine ⟨w, c, li, sp.trans (Set.ext fun u => ?_), c0, fun l S => (eval₂_map _ _ _ _).trans (v l S)⟩
    rw [tangent_space_iff_jacobian_kernel o, tangent_space_iff_jacobian_kernel o']
    simp only [span_2, pderiv_map, eval₂_map]
end ideal_saturation_main_theorems
