import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace base_field_approximation

section Norms

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem sup_split_fin_append {m n : ℕ} (g : Fin (m + n) → ℝ≥0) :
    Finset.univ.sup g = Finset.univ.sup (g ∘ Fin.castAdd n) ⊔ Finset.univ.sup (g ∘ Fin.natAdd m) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_)
    (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · induction i using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := g ∘ Fin.castAdd n) (Finset.mem_univ i))
    | right i => exact le_sup_of_le_right (Finset.le_sup (f := g ∘ Fin.natAdd m) (Finset.mem_univ i))
  · exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · exact Finset.le_sup (f := g) (Finset.mem_univ _)

theorem norm_bound_append_left {m n : ℕ} {ν : V → ℝ≥0} {e : Fin m → V} {e' : Fin n → V}
    (h : orthogonal_basis b ν (Fin.append e e')) : orthogonal_basis b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [Fin.sum_univ_add, sup_split_fin_append] at h1
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
    Function.comp_def, map_zero] at h1
  rw [h1]
  exact le_antisymm (sup_le le_rfl (Finset.sup_le fun _ _ => by simp)) le_sup_left

theorem norm_bound_via_span_and_duals {ρ r : ℕ} (hN : valuation_lattice_structure Ω (V × (Fin r → Ω)) Ω b) {ν : V → ℝ≥0} {W : Submodule Ω V}
    {η : Fin ρ → V} (hη : orthogonal_basis b ν η) (hs : Submodule.span Ω (Set.range η) = W) (ξ : Fin r → V →ₗ[Ω] Ω) :
    has_orthogonal_basis b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W := by
  let N : V × (Fin r → Ω) → ℝ≥0 := fun p => ν p.1 ⊔ Finset.univ.sup fun a => b (p.2 a)
  let f : V →ₗ[Ω] V × (Fin r → Ω) := LinearMap.prod LinearMap.id (LinearMap.pi ξ)
  let e₀ : Fin (ρ + r) → V × (Fin r → Ω) :=
    Fin.append (fun i => (η i, 0)) (fun j => (0, Pi.single j 1))
  have hsum : ∀ a : Fin (ρ + r) → Ω,
      ∑ i, a i • e₀ i = (∑ i, a (Fin.castAdd r i) • η i, fun j => a (Fin.natAdd ρ j)) := by
    intro a
    rw [Fin.sum_univ_add]
    ext j
    · simp [e₀, Prod.fst_sum]
    · simp [e₀, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have h_witness_3 : orthogonal_basis b N e₀ := by
    intro a
    rw [hsum, sup_split_fin_append]
    show ν _ ⊔ _ = _
    rw [hη]
    rfl
  have hle : W.map f ≤ Submodule.span Ω (Set.range e₀) := by
    rw [← hs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hfi : f (η i) = e₀ (Fin.castAdd r i) + ∑ j, ξ j (η i) • e₀ (Fin.natAdd ρ j) := by
      ext j
      · simp [e₀, f, Prod.fst_sum]
      · simp [e₀, f, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [SetLike.mem_coe, hfi]
    exact add_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  obtain ⟨r₁, s₁, e, e', orthogonal_bracket_yields_scalar, -, orthogonal_basis_2⟩ := hN.sub N _ (W.map f) ⟨_, e₀, rfl, h_witness_3⟩ hle
  have norm_append_left := norm_bound_append_left orthogonal_basis_2
  have hfe : ∀ i, f (e i).1 = e i := fun i => by
    have hi : e i ∈ W.map f := orthogonal_bracket_yields_scalar ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨w, -, hw⟩ := hi
    rw [← hw]
    rfl
  refine ⟨r₁, fun i => (e i).1, ?_, fun a => ?_⟩
  · have hfst : (LinearMap.fst Ω V (Fin r → Ω)).comp f = LinearMap.id := LinearMap.ext fun _ => rfl
    have hcomp : (fun i => (e i).1) = (LinearMap.fst Ω V (Fin r → Ω)) ∘ e := rfl
    rw [hcomp, Set.range_comp, ← Submodule.map_span, orthogonal_bracket_yields_scalar, ← Submodule.map_comp, hfst, Submodule.map_id]
  · have h2 : f (∑ i, a i • (e i).1) = ∑ i, a i • e i := by
      simp only [map_sum, map_smul, hfe]
    rw [show (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) (∑ i, a i • (e i).1) =
      N (f (∑ i, a i • (e i).1)) from rfl, h2]
    exact norm_append_left a

theorem integer_span_unit_char {ρ : ℕ} (v : Fin ρ → Ω) :
    v ∈ Submodule.span b.integer (Set.range fun j : Fin ρ => (Pi.single j 1 : Fin ρ → Ω)) ↔
      ∀ j, b (v j) ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    | zero => simp
    | add x y _ _ hx hy => exact fun i => (b.map_add _ _).trans (max_le (hx i) (hy i))
    | smul c x _ hx =>
      intro i
      have hc : (c • x) i = (c : Ω) * x i := rfl
      rw [hc, map_mul]
      exact mul_le_one' c.2 (hx i)
  · intro h
    have frame_derivative_formula : v = ∑ j, (⟨v j, h j⟩ : b.integer) • (Pi.single j 1 : Fin ρ → Ω) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · show v i = v i * (Pi.single i 1 : Fin ρ → Ω) i
        simp
      · intro j _ hj
        show v j * (Pi.single j 1 : Fin ρ → Ω) i = 0
        simp [Ne.symm hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [frame_derivative_formula]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Norms

end base_field_approximation

theorem extended_scheme_implies_base_field_approximation : prop_implication_e_extended_scheme_cofinal_bounds := by
  intro k L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd
  have hball : ∀ v, v ∈ bounded_degree_set b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := by
    obtain ⟨hc1, he⟩ := hd.analytic_factorization_through_s
    have h0 : (0 : Fin ρ → Ω) ∈ (e_image_finset d : Set (Fin ρ → Ω)) := he ▸ Set.mem_insert _ _
    obtain ⟨i₀, hi₀, -⟩ := Finset.mem_image.1 h0
    intro v
    rw [← base_field_approximation.integer_span_unit_char, ← Submodule.span_insert_zero, ← he]
    constructor
    · intro h
      simpa [hc1 i₀ hi₀] using h i₀ hi₀
    · intro h i hi
      rw [hc1 i hi, one_smul]
      exact h
  refine ⟨⟨c, fun v frame_derivative_formula => ?_⟩, fun y hy => ?_⟩
  · have hv' := (hball v).1 frame_derivative_formula
    rw [dotProduct, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [mul_right_comm, mul_comm (E.κ j), map_mul]
    exact mul_le_one' (hc.base j) (hv' j)
  · set ν := norm_closure b.1 (special_element_set_scheme_height_bounds_3 E.X b.1 M P) with hν
    set μ : F → ℝ≥0 := ν ⊔ fun q => Finset.univ.sup fun a => b.1 (ξ a q) with hμ
    have hN := k.combined_axioms.norm Ω F Ω b.1
    have h1 : has_orthogonal_basis b.1 ν (E.X.R 2 0) := ⟨ρ, η, hE.span, hA.ball⟩
    have h2 : has_orthogonal_basis b.1 μ (E.X.R 2 0) :=
      base_field_approximation.norm_bound_via_span_and_duals (k.combined_axioms.norm Ω (F × (Fin r → Ω)) Ω b.1) hA.ball hE.span ξ
    obtain ⟨r', e, cc, orthogonal_bracket_yields_scalar, norm_append_left, h_orthogonal_8, h_annulus_bound⟩ := hN.common ν μ _ h1 h2
    obtain rfl : ρ = r' := (has_orthogonal_basis.finrank_eq_span_dim hA.ball hE.span).symm.trans (has_orthogonal_basis.finrank_eq_span_dim norm_append_left orthogonal_bracket_yields_scalar)
    have hmem : ∀ i, cc i • e i ∈ Submodule.span Ω (Set.range η) := fun i => by
      rw [hE.span, ← orthogonal_bracket_yields_scalar]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    choose m hm using fun i => orthogonal_basis.basis_image_in_span (e := η) _ (hmem i)
    have hcc : ∀ i, cc i ≠ 0 := fun i h0 => by
      have h3 := h_orthogonal_8.apply i
      rw [h0, zero_smul, h_orthogonal_8.witt_map_zero] at h3
      exact zero_ne_one h3
    have det_bound_divisibility : b.1 (Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω)) = ∏ i, b.1 (cc i) := by
      have h3 := hN.det_divided_formula ν ρ η m hA.ball
      have h4 := hN.det_divided_formula ν ρ e (Matrix.diagonal cc) norm_append_left
      have h5 : (fun i => ∑ j, Matrix.diagonal cc i j • e j) = fun i => ∑ j, m i j • η j := by
        funext i
        rw [← hm i]
        simp [Matrix.diagonal_apply, ite_smul]
      rw [← h3, ← h5, h4, Matrix.det_diagonal, map_prod]
    have h_scalar_det_zero : Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω) ≠ 0 := fun h0 => by
      have h3 : ∏ i, b.1 (cc i) = 0 := by rw [← det_bound_divisibility, h0, map_zero]
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
      exact hcc i ((Valuation.zero_iff _).1 hi)
    refine ⟨1, m, fun v frame_derivative_formula => ?_, fun j => ⟨?_, fun a => ?_⟩, h_scalar_det_zero, ?_⟩
    · have height_bound_bilinear : Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω) =
          Set.range fun j : Fin ρ => (Pi.single j 1 : Fin ρ → Ω) := by
        congr 1
        funext j i
        simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [height_bound_bilinear, base_field_approximation.integer_span_unit_char]
      exact (hball v).1 frame_derivative_formula
    · rw [hball]
      intro l
      have h7 : ν (cc j • e j) ≤ 1 := le_sup_left.trans (h_orthogonal_8.apply j).le
      have z_sub_x_ne_zero : ν (∑ i, m j i • η i) = Finset.univ.sup fun i => b.1 (m j i) := hA.ball (m j)
      rw [hm j, z_sub_x_ne_zero] at h7
      exact (Finset.le_sup (f := fun l => b.1 (m j l)) (Finset.mem_univ l)).trans h7
    · have h7 : b.1 (ξ a (cc j • e j)) ≤ 1 :=
        (le_sup_of_le_right (Finset.le_sup (f := fun a => b.1 (ξ a (cc j • e j))) (Finset.mem_univ a))).trans
          (h_orthogonal_8.apply j).le
      convert h7 using 2
      rw [hm j, map_sum]
      simp only [Matrix.mulVec, dotProduct, hE.triple_from_pair, map_smul, smul_eq_mul, mul_comm]
    · rw [Matrix.det_one, map_one, valuation_one_eq_zero_reduced_basis_valuation, sub_zero, det_bound_divisibility,
        valuation_finset_prod_reduced_basis_valuation _ _ fun i _ => (Valuation.ne_zero_iff _).2 (hcc i), ← h_annulus_bound]
      exact hy

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
