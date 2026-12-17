module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

namespace dual_map_properties

variable {E F : Type} [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] {g : ℕ}

theorem dual_map_scalar_mul (b φ : F) (x : Fin g → F) : eval_2 dual_algebraic_closure_Q (b * φ) x = b • eval_2 dual_algebraic_closure_Q φ x := by
  simp [eval_2, mul_smul]

theorem dual_map_finite_sum {ι : Type} (s : Finset ι) (φ : ι → F) (x : Fin g → F) :
    eval_2 dual_algebraic_closure_Q (∑ k ∈ s, φ k) x = ∑ k ∈ s, eval_2 dual_algebraic_closure_Q (φ k) x := by
  simp [eval_2, Finset.sum_smul]

theorem dual_map_algebra_homomorphism_compat (h : dual_wronskian_transfer_dual_space_heights_3) (i : E →ₐ[dual_algebraic_closure_Q] F) {n : ℕ} (φ : E) (x : Fin g → E) (a : Fin n → E)
    (f : Fin n → Fin g → E) (e : eval_2 dual_algebraic_closure_Q φ x = ∑ j, eval_2 dual_algebraic_closure_Q (a j) (f j)) :
    eval_2 dual_algebraic_closure_Q (i φ) (i ∘ x) = ∑ j, eval_2 dual_algebraic_closure_Q (i (a j)) (i ∘ f j) := by
  have := (h dual_algebraic_closure_Q E dual_algebraic_closure_Q F (RingHom.id _) (i : E →+* F) g (n + 1) (Fin.cons φ fun j => -a j) (Fin.cons x f)
    (RingHom.ext i.commutes)).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e, ← Finset.sum_add_distrib]
      simp [eval_2, neg_smul])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ] at this
  rw [← sub_eq_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa [eval_2, neg_smul] using this

theorem map (h : dual_wronskian_transfer_dual_space_heights_3) (i : E →ₐ[dual_algebraic_closure_Q] F) {φ : E} {x : Fin g → E} {φ' : F} {x' : Fin g → F} {c : dual_algebraic_closure_Q}
    (hc : lattice_matrix_approximation φ x) (e : eval_2 dual_algebraic_closure_Q φ' x' = eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q F c * i φ) (i ∘ x)) :
    lattice_matrix_approximation φ' x' := by
  classical
  obtain ⟨c₀, 𝒮, hc₀, hO, hS⟩ := hc
  by_cases hc0 : c = 0
  · refine ⟨1, {∅}, one_ne_zero, fun O => ⟨∅, Finset.mem_singleton_self _, by simp⟩,
      fun S _ => ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩⟩
    rw [dual_map_scalar_mul, e, hc0]
    simp [eval_2]
  · refine ⟨c₀ * c⁻¹, 𝒮.image (Finset.image i), mul_ne_zero hc₀ (inv_ne_zero hc0), fun O => ?_, ?_⟩
    · obtain ⟨S, comap_membership, comap_witness⟩ := hO (O.comap (i : E →+* F))
      refine ⟨S.image i, Finset.mem_image_of_mem _ comap_membership, fun z hz => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (comap_witness w hw)
    · intro S' hS'
      obtain ⟨S, comap_membership, rfl⟩ := Finset.mem_image.1 hS'
      obtain ⟨n, a, f, hmem, hf⟩ := hS S comap_membership
      refine ⟨n, fun j => i (a j), fun j => i ∘ f j, fun j => ⟨?_, fun k => ?_⟩, ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 (hmem j).1))
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 ((hmem j).2 k)))
      · have key := dual_map_algebra_homomorphism_compat h i _ x a f hf
        have : eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q F (c₀ * c⁻¹) * φ') x' = eval_2 dual_algebraic_closure_Q (i (algebraMap dual_algebraic_closure_Q E c₀ * φ)) (i ∘ x) := by
          rw [dual_map_scalar_mul, e, ← dual_map_scalar_mul]
          congr 1
          simp only [map_mul, AlgHom.commutes]
          rw [← mul_assoc, mul_assoc (algebraMap dual_algebraic_closure_Q F c₀), ← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
        rw [this, key]
        rfl

theorem dual_map_product_expansion (hB : dual_kaehler_jacobian_transcendence) (hP : dual_kaehler_differential_transfer) {J : Type} [Fintype J] [DecidableEq J] {E : J → Type}
    [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)] (i : ∀ j, E j →ₐ[dual_algebraic_closure_Q] F) {G : ℕ}
    (e : Fin G ≃ J × Fin g) (x : ∀ j, Fin g → E j) (hx : ∀ j, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (x j)) (b : ∀ j, E j) (n : J → ℕ)
    (a : ∀ j, Fin (n j) → E j) (f : ∀ j, Fin (n j) → Fin g → E j)
    (hb : ∀ j, eval_2 dual_algebraic_closure_Q (b j) (x j) = ∑ k, eval_2 dual_algebraic_closure_Q (a j k) (f j k)) :
    eval_2 dual_algebraic_closure_Q (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2)) =
      ∑ κ : (∀ j, Fin (n j)), eval_2 dual_algebraic_closure_Q (∏ j, i j (a j (κ j))) fun m => i _ (f (e m).1 (κ (e m).1) (e m).2) := by
  classical
  have key : ∀ j k, ∃ β : E j, eval_2 dual_algebraic_closure_Q β (x j) = eval_2 dual_algebraic_closure_Q (a j k) (f j k) := by
    intro j k
    obtain ⟨-, -, D, hD⟩ := (hB dual_algebraic_closure_Q (E j) g (x j)).2.2 (hx j)
    exact ⟨_, ((hB dual_algebraic_closure_Q (E j) g (x j)).1 (a j k) (f j k) (Matrix.of fun r l => D l (f j k r)) fun r => hD _).symm⟩
  choose β hβ using key
  have hsum : ∀ j, b j = ∑ k, β j k := by
    intro j
    refine (((hB dual_algebraic_closure_Q (E j) g (x j)).2.2 (hx j)).1 (eval_2 dual_algebraic_closure_Q (b j) (x j))).unique rfl ?_
    rw [hb j, dual_map_finite_sum]
    exact Finset.sum_congr rfl fun k _ => (hβ j k).symm
  calc eval_2 dual_algebraic_closure_Q (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2))
      = eval_2 dual_algebraic_closure_Q (∏ j, ∑ k, i j (β j k)) (fun m => i _ (x (e m).1 (e m).2)) := by
        simp_rw [hsum, map_sum]
    _ = eval_2 dual_algebraic_closure_Q (∑ κ : (∀ j, Fin (n j)), ∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ κ : (∀ j, Fin (n j)), eval_2 dual_algebraic_closure_Q (∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) :=
        dual_map_finite_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun κ _ =>
        hP J E F i g G e (fun j => β j (κ j)) (fun j => a j (κ j)) x (fun j => f j (κ j)) hx fun j => hβ j (κ j)

theorem prod_2 (hB : dual_kaehler_jacobian_transcendence) (hP : dual_kaehler_differential_transfer) :
    product_height_bound_dual_space_heights fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, lattice_matrix_approximation (φ j) (x j)) → lattice_matrix_approximation ψ y := by
  classical
  intro J _ E _ _ F _ _ i g G e φ x _ _ hx _ hc
  choose c 𝒮 hc0 hO hS using hc
  choose n a f hmem hf using hS
  let A : ∀ s : (∀ j, {S // S ∈ 𝒮 j}), (∀ j, Fin (n j (s j).1 (s j).2)) → F :=
    fun s κ => ∏ j, i j (a j (s j).1 (s j).2 (κ j))
  let B : ∀ s : (∀ j, {S // S ∈ 𝒮 j}), (∀ j, Fin (n j (s j).1 (s j).2)) → Fin G → F :=
    fun s κ m => i (e m).1 (f (e m).1 (s (e m).1).1 (s (e m).1).2 (κ (e m).1) (e m).2)
  let T : (∀ j, {S // S ∈ 𝒮 j}) → Finset F :=
    fun s => Finset.univ.image (A s) ∪ Finset.univ.biUnion fun κ => Finset.univ.image (B s κ)
  have hA : ∀ s κ, A s κ ∈ T s := fun s κ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  have hB' : ∀ s κ m, B s κ m ∈ T s := fun s κ m =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ κ, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩)
  refine ⟨∏ j, c j, Finset.univ.image T, Finset.prod_ne_zero_iff.2 fun j _ => hc0 j, fun O => ?_, ?_⟩
  · have h_comap_bound := fun j => hO j (O.comap (i j : E j →+* F))
    choose S comap_membership comap_witness using h_comap_bound
    refine ⟨T fun j => ⟨S j, comap_membership j⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z hz => ?_⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hz
      exact prod_mem fun j _ => ValuationSubring.mem_comap.1 (comap_witness j _ (Finset.mem_coe.1 (hmem j _ _ (κ j)).1))
    · obtain ⟨κ, -, hz⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (comap_witness _ _ (Finset.mem_coe.1 ((hmem _ _ _ _).2 _)))
  · intro S' hS'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hS'
    let eq := Fintype.equivFin (∀ j, Fin (n j (s j).1 (s j).2))
    refine ⟨Fintype.card (∀ j, Fin (n j (s j).1 (s j).2)), fun t => A s (eq.symm t), fun t => B s (eq.symm t),
      fun t => ⟨Finset.mem_coe.2 (hA _ _), fun m => Finset.mem_coe.2 (hB' _ _ _)⟩, ?_⟩
    have h1 : algebraMap dual_algebraic_closure_Q F (∏ j, c j) * ∏ j, i j (φ j) = ∏ j, i j (algebraMap dual_algebraic_closure_Q (E j) (c j) * φ j) := by
      simp only [map_prod, map_mul, AlgHom.commutes, Finset.prod_mul_distrib]
    rw [h1, dual_map_product_expansion hB hP i e x hx _ (fun j => n j (s j).1 (s j).2) (fun j => a j (s j).1 (s j).2)
      (fun j => f j (s j).1 (s j).2) fun j => hf j _ _]
    exact (eq.symm.sum_comp fun κ => eval_2 dual_algebraic_closure_Q (A s κ) (B s κ)).symm

end dual_map_properties

public theorem dual_main_theorem_dual_space_heights_4 : dual_prop_f_dual_space_heights_2 := fun hB hM hP =>
  ⟨fun _ _ _ _ _ _ i _ _ _ _ _ _ hc e => dual_map_properties.map hM i hc e, dual_map_properties.prod_2 hB hP⟩

end bounded_height_framework_2.gaussian_theta_transformations.Dual
