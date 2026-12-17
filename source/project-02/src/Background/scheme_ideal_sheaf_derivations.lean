import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_subscheme
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.formally_smooth_chart
import Background.list_perm_invariance
import Background.derivation_lift_principal
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_2
import Background.det_ideal_kahler
import Background.affine_scheme_ideal_maps
import Background.scheme_structure_morphism
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

section h_section_19

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

private theorem scheme_morphism_presheaf_compat {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

end h_section_19

section section_context_3

variable {X : Scheme.{u}}

theorem affine_open_ideal_membership_compat {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ U) {x : X} (hx : x ∈ V) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE hVU).op).hom f ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      f ∈ (hU.primeIdealOf ⟨x, hVU hx⟩).asIdeal := by
  have hbo : X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) = V ⊓ X.basicOpen f := by
    simp
  constructor
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen f := section_not_in_prime_implies_basic_open hU (hVU hx) f hf
    refine not_in_basic_open_of_ideal_membership hV hx _ hmem ?_
    rw [hbo]
    exact ⟨hx, hxb⟩
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) :=
      section_not_in_prime_implies_basic_open hV hx _ hf
    rw [hbo] at hxb
    exact not_in_basic_open_of_ideal_membership hU (hVU hx) f hmem hxb.2

end section_context_3

section h_section_13

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem derivation_matrix_determinant_mod_ideal {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have h_matrix_def_2 : (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b)))
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b)))
        * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rcases h b with frame_derivative_formula | hxb
    · simp [Matrix.mul_diagonal, frame_derivative_formula]
    · have hx0 : (Ideal.Quotient.mk m) (x b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxb
      simp [Matrix.mul_diagonal, Derivation.leibniz, hx0, mul_comm]
  have h1 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (v b * x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b))).det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b))).det := by
    rw [RingHom.map_det]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_prod, h1, h2, h_matrix_def_2,
    Matrix.det_mul, Matrix.det_diagonal, sub_self]

theorem derivation_det_not_in_comap_ideal_ideal_sheaf_smooth_resolution_2 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (q : R →+* S) (δ : ι → Derivation k R R)
    (δ' : ι → Derivation k S S)
    (h_step : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S)
    (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m)
    (det_bound_divisibility : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hcon
  rw [Ideal.mem_comap] at hcon
  have h_matrix_def_2 : q.mapMatrix (Matrix.of fun a b : ι => δ a (f b))
      = Matrix.of fun a b : ι => δ' a ((v b : S) * x b) := by
    ext a b
    show q (δ a (f b)) = δ' a ((v b : S) * x b)
    rw [h_step, hf]
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, h_matrix_def_2]
  rw [hq] at hcon
  have hv1 : ∀ b : ι, ((v b : S)) = 1 ∨ x b ∈ m := by
    intro b
    rcases h b with hb | hb
    · exact Or.inl (by rw [hb, Units.val_one])
    · exact Or.inr hb
  have h3 := derivation_matrix_determinant_mod_ideal (k := k) δ' (fun b : ι => ((v b : S))) x m hv1
  have h4 : (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, ((v b : S)) ∈ m := by
    have h5 := Ideal.sub_mem m hcon h3
    simpa using h5
  have hp : IsUnit (∏ b : ι, ((v b : S))) :=
    Finset.prod_induction (fun b : ι => ((v b : S))) IsUnit (fun r s hr hs => hr.mul hs)
      isUnit_one fun b _ => (v b).isUnit
  exact hm (Ideal.eq_top_of_isUnit_mem m h4 (det_bound_divisibility.mul hp))

end h_section_13

section h_section_14

theorem kaehler_differential_det_matrix_identity (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra k S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (w : ι → S) :
    (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k ι S).det
        (fun i : ι => KaehlerDifferential.D k S (w i)) =
      (Matrix.of fun i j : ι => integral_closure_kahler_differential.kaehler_differential_derivation k ι S i (w j)).det := by
  have hM : (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k ι S).toMatrix
        (fun i : ι => KaehlerDifferential.D k S (w i))
      = Matrix.of fun i j : ι => integral_closure_kahler_differential.kaehler_differential_derivation k ι S i (w j) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [integral_closure_kahler_differential.kaehler_differential_derivation_apply]
  rw [Module.Basis.det_apply, hM]

end h_section_14

section approximation_data_dual_basis_matrix_structure

private theorem scheme_morphism_prime_ideal_comap {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen (f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ f ⁻¹ᵁ U) :
    (hU.primeIdealOf ⟨f.base y, hy⟩).asIdeal
      = Ideal.comap (Scheme.Hom.app f U).hom (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hbo : ∀ s : Γ(Q, U),
      f ⁻¹ᵁ Q.basicOpen s = Y.basicOpen ((Scheme.Hom.app f U).hom s) := by
    intro s
    simp
  ext s
  simp only [Ideal.mem_comap]
  constructor
  · intro hs
    by_contra hcon
    have hyb : y ∈ Y.basicOpen ((Scheme.Hom.app f U).hom s) :=
      section_not_in_prime_implies_basic_open hW hy _ hcon
    rw [← hbo s] at hyb
    exact not_in_basic_open_of_ideal_membership hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      section_not_in_prime_implies_basic_open hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact not_in_basic_open_of_ideal_membership hW hy _ hs hyb

private theorem ideal_sheaf_support_point_lift {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx

private theorem ideal_sheaf_basic_open_refinement {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have affine_open_image : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := subscheme_preimage_of_affine_open_is_affine_open H hU
  obtain ⟨g, h_valuation_bound, hyg⟩ :=
    affine_open_image.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans h_valuation_bound inf_le_left

private theorem unit_scaling_preserves_ideal_span {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
    (a b : ι → R) (h : ∀ i ∈ s, ∃ u : R, IsUnit u ∧ a i = u * b i) :
    Ideal.span (a '' s) = Ideal.span (b '' s) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, -, hu⟩ := h i hi
    rw [hu]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, hunit, hu⟩ := h i hi
    obtain ⟨u', hu'⟩ := hunit.exists_left_inv
    have hb : b i = u' * a i := by
      rw [hu, ← mul_assoc, hu', one_mul]
    rw [hb]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

private theorem fin_equiv_excluding_element {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (h_all_indices : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (h_indexed_bound : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (sieve_bound : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (h_remaining_cond : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ pair_element : {pair_element : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((pair_element : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((pair_element : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨pair_element, i₀, hi₀, bdd_above_cond⟩
    obtain ⟨b, hb⟩ := h_remaining_cond i₀ hi₀ _ bdd_above_cond
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := h_all_indices i₀ i hi₀ hi _ bdd_above_cond hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ h_gj_eq_zero
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [h_gj_eq_zero]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := h_indexed_bound i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {pair_element : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((pair_element : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ pair_element, g pair_element = b}, ∀ pair_element, ((e1 pair_element : {b : Fin m // ∃ pair_element, g pair_element = b}) : Fin m)
        = g pair_element := by
    refine ⟨Equiv.ofBijective (fun pair_element => ⟨g pair_element, ⟨pair_element, rfl⟩⟩) ⟨?_, ?_⟩, fun pair_element => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, pair_element, rfl⟩
      exact ⟨pair_element, rfl⟩
  obtain ⟨e1, e1_property⟩ := he1
  have finrank_eq_card_x : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {pair_element : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((pair_element : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {pair_element : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((pair_element : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ pair_element, g pair_element = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ pair_element, g pair_element = b} :=
    Fintype.card_subtype_compl _
  have h_card_eq_degree := Fintype.card_congr e1
  have card_fin_m : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {pair_element : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((pair_element : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ pair_element, g pair_element = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (pair_element : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((pair_element : Fin n))), σ pair_element = g ⟨pair_element, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun pair_element : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((pair_element : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ pair_element, g pair_element = b))), ?_⟩
    intro pair_element hQ
    have hsymm : (Equiv.sumCompl (fun pair_element : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((pair_element : Fin n)))).symm pair_element = Sum.inl ⟨pair_element, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ pair_element, g pair_element = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun pair_element : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((pair_element : Fin n)))).symm pair_element)) = g ⟨pair_element, hQ⟩
    rw [hsymm]
    show ((e1 ⟨pair_element, hQ⟩ : {b : Fin m // ∃ pair_element, g pair_element = b}) : Fin m) = g ⟨pair_element, hQ⟩
    exact e1_property ⟨pair_element, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have h_ne_erase : j ≠ j₀ := by
    intro hcon
    exact sieve_bound i hi (by rw [hγ, hcon])
  have h_good_pair : ∃ i', i' < len ∧ γ i' = some (((⟨j, h_ne_erase⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, h_ne_erase⟩, h_good_pair⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, h_ne_erase⟩, h_good_pair⟩ i hi hγ).symm.trans hb)
  have decomp_partition : σ ⟨j, h_ne_erase⟩ = b := by
    rw [hσ ⟨j, h_ne_erase⟩ h_good_pair, hgb]
  have hfin : σ.symm b = ⟨j, h_ne_erase⟩ := by
    rw [← decomp_partition, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin

end approximation_data_dual_basis_matrix_structure

section ramification_height

variable {X : Scheme.{u}} {k : Type u} [Field k]

private theorem subscheme_appLE_coordinate_compat {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : tale_chart_data p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (partial_derivative_via_chart hU c (fin_compl_order_embedding n {j₀} i) r)
      = partial_derivative_via_chart (subscheme_preimage_of_affine_open_is_affine_open H hU)
          (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have affine_open_image : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := subscheme_preimage_of_affine_open_is_affine_open H hU
  let structure_alg : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let algebra_instance_9 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    structure_morphism_algebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let alg_inst_7 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_scalar_tower_7 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.chart_scalar_tower
  have h_formally_etale_11 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.chart_algebra_formally_etale hU
  let alg_structure_3 : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₀} hH).algebra
  have scalar_tower : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₀} hH).chart_scalar_tower
  have formally_etale_6 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₀} hH).chart_algebra_formally_etale affine_open_image
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact appLE_element_wise_compatibility k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have h_pi_surjective : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have existence_of_differentiable_determinant_function : RingHom.ker π.toRingHom = Ideal.span ({c.mv_polynomial_var_image j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.mv_polynomial_var_image '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.ideal_sheaf_data_span hU H {j₀} hH
    have h3 : (c.mv_polynomial_var_image '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.mv_polynomial_var_image j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have kernel_nonzero : fin_compl_order_embedding n {j₀} i ≠ j₀ := by
    have hnm := fin_compl_order_embedding_notin_S n {j₀} i
    simpa using hnm
  have hD0 : (integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (fin_compl_order_embedding n {j₀} i))) (c.mv_polynomial_var_image j₀) = 0 := by
    rw [← c.chart_aeval_eq j₀]
    refine integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (fin_compl_order_embedding n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact kernel_nonzero (congrArg ULift.down hcon)
  set δ := integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (fin_compl_order_embedding n {j₀} i)) with h_det_eq_8
  set δ' := lift_derivation_along_principal_kernel π h_pi_surjective (c.mv_polynomial_var_image j₀) existence_of_differentiable_determinant_function δ hD0 with set_delta_prime
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    lifted_derivation_maps_image π h_pi_surjective (c.mv_polynomial_var_image j₀) existence_of_differentiable_determinant_function δ hD0 z
  have complex_sign_to_zmod2 : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : integral_closure_kahler_differential.mv_polynomial_var_image k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₀} hH).mv_polynomial_var_image b.down :=
      (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₀} hH).chart_aeval_eq b.down
    have hcd : (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₀} hH).mv_polynomial_var_image b.down
        = π (c.mv_polynomial_var_image (fin_compl_order_embedding n {j₀} b.down)) :=
      tale_chart_data.chart_restrict_vector_coord c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.mv_polynomial_var_image (fin_compl_order_embedding n {j₀} b.down)) = 1 := by
        rw [hb, h_det_eq_8, ← c.chart_aeval_eq (fin_compl_order_embedding n {j₀} i)]
        exact integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (fin_compl_order_embedding n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.mv_polynomial_var_image (fin_compl_order_embedding n {j₀} b.down)) = 0 := by
        rw [h_det_eq_8, ← c.chart_aeval_eq (fin_compl_order_embedding n {j₀} b.down)]
        refine integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (fin_compl_order_embedding n {j₀} i)) (ULift.up (fin_compl_order_embedding n {j₀} b.down)) ?_
        intro hcon
        exact hb ((fin_compl_order_embedding n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have h_delta_eq_kahler : δ' = integral_closure_kahler_differential.kaehler_differential_derivation k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [integral_closure_kahler_differential.derivation_basis_expansion_integral_closure_kahler_differential k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [complex_sign_to_zmod2]
  show π (δ r) = integral_closure_kahler_differential.kaehler_differential_derivation k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← h_delta_eq_kahler]
  exact (hdesc r).symm

end ramification_height

section finsupp_weight_filtration

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem smooth_ideal_sheaf_inductive_step (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : tale_covering_condition p (H :: N))
    (morphism_evaluation_at_points : locally_generated_by_chart (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    ideal_sheaf_data_kernel_condition p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (ideal_sheaf_data_le_composite_kernel H Z) hx
  have h_smooth_subscheme : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have locally_finite_type : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := ideal_sheaf_support_point_lift H hxH
  obtain ⟨U₀, h_neighborhood_2, n₀, c₀, a₀, hn_second_component, h_last_component_26, h_obtained_last⟩ := hN.2 x
  obtain ⟨U₁, hU₁, h_gaussian_emb, h_affine_open_subset⟩ := exists_isAffineOpen_mem_and_subset h_neighborhood_2
  have h_forall_i_7 : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → ideal_sheaf_data_restrict ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          ideal_sheaf_data_restrict ((H :: N)[i]'hi) U₁ = (c₀.restrict_embedding_to_smaller_subalgebra h_affine_open_subset).pullback_ideal {j}) := by
    intro i hi
    exact ⟨fun hn => section_top_restriction_top _ h_affine_open_subset (h_last_component_26 i hi hn),
      fun j hj => section_restriction_compat h_affine_open_subset c₀ _ {j} (h_obtained_last i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, hypothesis_name⟩ :=
    tale_data_local_refinement (H :: N) x U₁ hU₁ h_gaussian_emb (c₀.restrict_embedding_to_smaller_subalgebra h_affine_open_subset) a₀ h_forall_i_7
      (fun i i' hi hi' j h1 h2 => hn_second_component i hi i' hi' j h1 h2)
  have cons_length_pos : 0 < (H :: N).length := by simp
  have h_alg_indep_apply : ideal_sheaf_data_restrict ((H :: N)[0]'cons_length_pos) U = ideal_sheaf_data_restrict H U := by simp
  obtain ⟨j₀, sieve_bound⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (vanishing_locus_complement H U x hxU ?_)
        rw [← h_alg_indep_apply]
        exact (hdesc 0 cons_length_pos).1 hc
    | some j => exact ⟨j, rfl⟩
  have h_sub_map_le_sub : ideal_sheaf_data_restrict H U = c.pullback_ideal {j₀} := by
    rw [← h_alg_indep_apply]
    exact (hdesc 0 cons_length_pos).2 j₀ sieve_bound
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have affine_open_image : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := subscheme_preimage_of_affine_open_is_affine_open H hU
  have hPx : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (affine_open_image.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have existence_special_eigenvector : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← existence_special_eigenvector]
    exact scheme_morphism_prime_ideal_comap H.subschemeι hU affine_open_image hyU
  have poly_arg_vanishes : y ∈ Z.support := by
    refine mem_support_of_ideal_le_prime Z affine_open_image hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have kernel_decomp_last : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [subscheme_ker_ideal_comap H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := ideal_sheaf_support_ideal_containment (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx kernel_decomp_last
    rw [hPx, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', coeff_zero_injective, h_twisted_none, h_exists_26, h_proper_analytic⟩ := morphism_evaluation_at_points y poly_arg_vanishes
  obtain ⟨V₁, hV₁, h_affine_open_subset_2, h_affine_subset⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', is_affine_u_prime, h_u_prime_3, obtain_fourth, h_matrix_product_one⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := ideal_sheaf_basic_open_refinement H hU V₁ hyU h_affine_open_subset_2
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have h_x_in_u : x ∈ U' := by
    rw [← hyx]
    exact h_u_prime_3
  have h_last_hypothesis_3 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := subscheme_preimage_of_affine_open_is_affine_open H is_affine_u_prime
  have ideal_sheaf_restrict_eq : ideal_sheaf_data_restrict H U' = (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).pullback_ideal {j₀} :=
    section_restriction_compat h_matrix_product_one c H {j₀} h_sub_map_le_sub
  have h_sheaf_restrict_2 : ideal_sheaf_data_restrict Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).pullback_ideal S' := by
    have h1 : ideal_sheaf_data_restrict Z V₁ = (c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).pullback_ideal S' :=
      section_restriction_compat h_affine_subset c' Z S' h_proper_analytic
    exact section_restriction_compat obtain_fourth (c'.restrict_embedding_to_smaller_subalgebra h_affine_subset) Z S' h1
  have hmn : m + 1 = n :=
    subscheme_covering_dim_shift p H is_affine_u_prime (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one) j₀ ideal_sheaf_restrict_eq h_last_hypothesis_3
      ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth) y h_u_prime_3 h_u_prime_3
  have prime_ideal_mem : (is_affine_u_prime.primeIdealOf ⟨x, h_x_in_u⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (h_last_hypothesis_3.primeIdealOf ⟨y, h_u_prime_3⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have existence_special_eigenvector : (⟨H.subschemeι.base y, h_u_prime_3⟩ : ↥U') = ⟨x, h_x_in_u⟩ := Subtype.ext hyx
    rw [← existence_special_eigenvector]
    exact scheme_morphism_prime_ideal_comap H.subschemeι is_affine_u_prime h_last_hypothesis_3 h_u_prime_3
  have h_pi_surjective : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', is_affine_u_prime⟩
  have h_ideal_sheaf_data_2 : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_last_hypothesis_3⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', is_affine_u_prime⟩) := fun D =>
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D H.subschemeι ⟨U', is_affine_u_prime⟩
      ⟨H.subschemeι ⁻¹ᵁ U', h_last_hypothesis_3⟩ le_rfl
  have n_eq_weakly_in : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ideal_sheaf_data_restrict (N[i]'hi) U' = (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).pullback_ideal {j} := by
    intro i hi j hij
    refine section_restriction_compat h_matrix_product_one c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have h_alpha_coord_eq : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_prime _ hU hxU ?_
    have fiber_product_construction : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.mv_polynomial_var_image '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.ideal_sheaf_data_span hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [fiber_product_construction, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have j_eq_j_prime : j' = j := by simpa using hj'
    subst j_eq_j_prime
    exact hypothesis_name (i + 1) (by simpa using hi) j' hij
  have gamma_successor_prop : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_prime _ h_last_hypothesis_3 h_u_prime_3 ?_
    rw [h_ideal_sheaf_data_2, Ideal.map_le_iff_le_comap, ← prime_ideal_mem]
    exact ideal_sheaf_support_ideal_containment _ is_affine_u_prime h_x_in_u (h_alpha_coord_eq i hi j hij)
  have h_gamma_step : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have h_lt_length_2 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := h_twisted_none i h_lt_length_2 hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_lt_length_2)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have h_in_ideal_prod : ideal_sheaf_data_restrict ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          section_top_restriction_top _ (le_trans obtain_fourth h_affine_subset) htop
        exact vanishing_locus_complement _ _ y h_u_prime_3 h_in_ideal_prod (gamma_successor_prop i hi j hij)
  have h_indexed_bound : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact coeff_zero_injective i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have h_all_indices : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have gamma_ne_j0 : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) cons_length_pos (by simpa using hi) j₀ sieve_bound hcon
    omega
  obtain ⟨ρ, hρ⟩ := fin_equiv_excluding_element hmn j₀ N.length (fun i => γ (i + 1)) a'
    h_all_indices h_indexed_bound gamma_ne_j0 (fun i hi j hij => h_gamma_step i hi j hij)
  have coeff_vanishing : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b) ∧
      ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b ∈
        (h_last_hypothesis_3.primeIdealOf ⟨y, h_u_prime_3⟩).asIdeal := by
    intro i hi j b hij hib
    have h_lt_length_2 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_lt_length_2)
        = (N[i]'hi).comap H.subschemeι := by simp
    have forall_index_3 : ideal_sheaf_data_restrict ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).pullback_ideal {b} := by
      have h1 := h_exists_26 i h_lt_length_2 b hib
      rw [hE] at h1
      have h2 := section_restriction_compat h_affine_subset c' _ {b} h1
      exact section_restriction_compat obtain_fourth (c'.restrict_embedding_to_smaller_subalgebra h_affine_subset) _ {b} h2
    have h_span_eq_top : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_last_hypothesis_3⟩
        = Ideal.span {((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b} := by
      have h := ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).ideal_sheaf_data_span h_last_hypothesis_3 _ {b} forall_index_3
      simpa using h
    have h_ideal_mem : (N[i]'hi).ideal ⟨U', is_affine_u_prime⟩
        = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j} := by
      have h := (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).ideal_sheaf_data_span is_affine_u_prime _ {j} (n_eq_weakly_in i hi j hij)
      simpa using h
    have ideal_map_stalk : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j)}
        = Ideal.span {((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b} := by
      rw [← h_span_eq_top, h_ideal_sheaf_data_2, h_ideal_mem, Ideal.map_span, Set.image_singleton]
    refine ⟨affine_open_principal_ideal_generator_associate (H.subschemeι ≫ p) h_last_hypothesis_3
      ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth) b _ ideal_map_stalk, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← h_span_eq_top]
    exact ideal_sheaf_support_ideal_containment _ h_last_hypothesis_3 h_u_prime_3 (gamma_successor_prop i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (lift_exists_5 : Γ(P, U'))
      (unit_val_x : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom lift_exists_5
          = (unit_val_x : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b ∧
      (unit_val_x = 1 ∨ ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b ∈
        (h_last_hypothesis_3.primeIdealOf ⟨y, h_u_prime_3⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        lift_exists_5 = (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, frame_derivative_formula⟩, hmem⟩ := coeff_vanishing i hi j b hij hib
      refine ⟨(c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j, v, frame_derivative_formula, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' h_eq_15
      have hii : i' = i := h_indexed_bound i' i hi' hi b h_eq_15 hib
      subst hii
      have j_eq_j_prime : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [j_eq_j_prime]
    · obtain ⟨lift_exists_5, h_second_component_5⟩ := h_pi_surjective (((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b)
      refine ⟨lift_exists_5, 1, ?_, Or.inl rfl, ?_⟩
      · rw [h_second_component_5]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose bound_n_H vb h_lift_second h_lift_bound_4 h_lift_extra_2 using hlift
  obtain ⟨w, hw0, h_norm_lt_rho⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = bound_n_H b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j₀
      else bound_n_H (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have kernel_nonzero : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j₀
        else bound_n_H (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = bound_n_H b
      rw [dif_neg kernel_nonzero]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), kernel_nonzero⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let algebra_morphism : Algebra k Γ(P, U') := structure_morphism_algebra k p U'
  let alg_inst_7 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).algebra
  have h_scalar_tower_7 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).chart_scalar_tower
  have h_formally_etale_11 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).chart_algebra_formally_etale is_affine_u_prime
  let alg_struct_3 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    structure_morphism_algebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let alg_structure_3 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).algebra
  have scalar_tower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).chart_scalar_tower
  have formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).chart_algebra_formally_etale h_last_hypothesis_3
  let mv_poly_alg : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).chart_restrict_ideal_sheaf_smooth_resolution_3 is_affine_u_prime H {j₀} ideal_sheaf_restrict_eq).algebra
  have h_scalar_tower_8 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).chart_restrict_ideal_sheaf_smooth_resolution_3 is_affine_u_prime H {j₀} ideal_sheaf_restrict_eq).chart_scalar_tower
  have h_formally_etale : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).chart_restrict_ideal_sheaf_smooth_resolution_3 is_affine_u_prime H {j₀} ideal_sheaf_restrict_eq).chart_algebra_formally_etale h_last_hypothesis_3
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have h_exists_index_2 : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      fin_compl_order_embedding n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact fin_compl_order_embedding_surjective_onto_compl n {j₀} (by simpa using (ρ b).2)
  choose mem_A_of h_algebra_map_id using h_exists_index_2
  have mem_a_injective : Function.Injective mem_A_of := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← h_algebra_map_id a, ← h_algebra_map_id b, hab]
    exact ρ.injective (Subtype.ext h)
  have mem_a_bijective : Function.Bijective mem_A_of := by
    refine (Fintype.bijective_iff_injective_and_card mem_A_of).mpr ⟨mem_a_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have h_step : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = integral_closure_kahler_differential.kaehler_differential_derivation k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (mem_A_of a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := subscheme_appLE_coordinate_compat is_affine_u_prime (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one) H j₀ ideal_sheaf_restrict_eq (mem_A_of a) r
    rw [h_algebra_map_id a] at h
    exact h
  have det_bound_divisibility : IsUnit (Matrix.of fun a b : Fin m =>
      integral_closure_kahler_differential.kaehler_differential_derivation k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (mem_A_of a))
        (((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (mem_A_of t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective mem_A_of mem_a_bijective).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, h_tau_6⟩ := hτ
    have h1 : IsUnit (((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            integral_closure_kahler_differential.kaehler_differential_derivation k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (mem_A_of a))
              (((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          integral_closure_kahler_differential.kaehler_differential_derivation k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (mem_A_of a))
            (((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        integral_closure_kahler_differential.kaehler_differential_basis_apply, h_tau_6,
        ← integral_closure_kahler_differential.kaehler_differential_derivation_apply,
        ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).chart_aeval_eq t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, h_fin_cover⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
      F 0 = ULift.up j₀ ∧ ∀ b : Fin m, F b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨fun t => if h : t = 0 then ULift.up.{u} j₀
      else ULift.up.{u} ((ρ (t.pred h) : Fin n)), ?_, ?_⟩
    · show (if h : (0 : Fin (m + 1)) = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ ((0 : Fin (m + 1)).pred h) : Fin n))) = ULift.up j₀
      exact dif_pos rfl
    · intro b
      show (if h : b.succ = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ (b.succ.pred h) : Fin n))) = ULift.up ((ρ b : Fin n))
      rw [dif_neg (Fin.succ_ne_zero b), Fin.pred_succ]
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨b₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · rw [hF0, h_fin_cover] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, h_fin_cover] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [h_fin_cover, h_fin_cover] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, h_e_succ⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact h_fin_cover b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).chart_aeval_eq j₀]
    exact integral_closure_kahler_differential.kaehler_differential_derivation_on_generators k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (bound_n_H b) := by
    ext a b
    show integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (bound_n_H b)
    rw [h_e_succ a, h_e_succ b, h_norm_lt_rho b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (bound_n_H b)).det := by
    rw [det_eq_submatrix_det_first_col_identity_equiv e _ hcol]
    exact congrArg Matrix.det hsub
  have h_not_mem_4 := derivation_det_not_in_comap_ideal_ideal_sheaf_smooth_resolution_2 (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => integral_closure_kahler_differential.kaehler_differential_derivation k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (mem_A_of a)))
    h_step bound_n_H vb (fun b => ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b) h_lift_second
    (h_last_hypothesis_3.primeIdealOf ⟨y, h_u_prime_3⟩).asIdeal
    (h_last_hypothesis_3.primeIdealOf ⟨y, h_u_prime_3⟩).isPrime.ne_top h_lift_bound_4 det_bound_divisibility
  have h_scalar_det_zero : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (is_affine_u_prime.primeIdealOf ⟨x, h_x_in_u⟩).asIdeal := by
    rw [hM, prime_ideal_mem]
    exact h_not_mem_4
  have h_det_kahler_basis : ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (is_affine_u_prime.primeIdealOf ⟨x, h_x_in_u⟩).asIdeal := by
    rw [kaehler_differential_det_matrix_identity k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact h_scalar_det_zero
  obtain ⟨V', h_v_exists_2, h_witness_110, h_x_in_set, c₃, hc₃⟩ :=
    algebra_instance_at_point is_affine_u_prime
      (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one) h_x_in_u w h_det_kahler_basis
  have v_le_u : V' ≤ U := le_trans h_witness_110 h_matrix_product_one
  have subscheme_preimage_le : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => h_witness_110 ha
  refine ⟨V', h_v_exists_2, h_x_in_set, n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine ideal_sheaf_data_from_span h_v_exists_2 c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', is_affine_u_prime⟩ = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j₀} := by
      have h := (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).ideal_sheaf_data_span is_affine_u_prime H {j₀} ideal_sheaf_restrict_eq
      simpa using h
    have h2 := ideal_sheaf_data_restriction_span H is_affine_u_prime h_v_exists_2 h_witness_110 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : ideal_sheaf_data_restrict (N[i]'hi) U = ⊤ := by simpa using h
    exact section_top_restriction_top _ v_le_u h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := h_gamma_step i hi j hij
    have num_den_bound : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have w_nonzero : w (ULift.up j) = (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j := by
      have h1 : w (ULift.up j) = bound_n_H b := by
        rw [← num_den_bound]
        exact h_norm_lt_rho b
      rw [h1]
      exact h_lift_extra_2 b i hi j hij hb
    refine ideal_sheaf_data_from_span h_v_exists_2 c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', is_affine_u_prime⟩ = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).mv_polynomial_var_image j} := by
      have h := (c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one).ideal_sheaf_data_span is_affine_u_prime _ {j} (n_eq_weakly_in i hi j hij)
      simpa using h
    have h2 := ideal_sheaf_data_restriction_span (N[i]'hi) is_affine_u_prime h_v_exists_2 h_witness_110 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, w_nonzero]
  · intro i i' hi hi' j h1 h2
    exact h_all_indices i i' hi hi' j h1 h2
  · have h_ideal_span_5 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', h_last_hypothesis_3⟩
        = Ideal.span (((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image '' (S' : Set (Fin m))) :=
      ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).ideal_sheaf_data_span h_last_hypothesis_3 Z S' h_sheaf_restrict_2
    have ideal_preimage : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', subscheme_preimage_of_affine_open_is_affine_open H h_v_exists_2⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE subscheme_preimage_le).op).hom ''
            (((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image '' (S' : Set (Fin m)))) :=
      ideal_sheaf_data_restriction_span Z h_last_hypothesis_3 (subscheme_preimage_of_affine_open_is_affine_open H h_v_exists_2)
        subscheme_preimage_le _ h_ideal_span_5
    rw [ideal_preimage, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (unit_scaling_preserves_ideal_span (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.mv_polynomial_var_image ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE subscheme_preimage_le).op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.restrict_embedding_to_smaller_subalgebra h_affine_subset).restrict_embedding_to_smaller_subalgebra obtain_fourth).mv_polynomial_var_image b) := by
      rw [hc₃ ((ρ b : Fin n)), scheme_morphism_presheaf_compat H.subschemeι h_witness_110 subscheme_preimage_le, h_norm_lt_rho b,
        h_lift_second b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE subscheme_preimage_le).op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩

end finsupp_weight_filtration

theorem smooth_ideal_sheaf_induction_main :
    ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      (H : P.IdealSheafData) (N : List P.IdealSheafData),
      tale_covering_condition p (H :: N) →
      ∀ Z : H.subscheme.IdealSheafData,
        locally_generated_by_chart (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι) →
        locally_generated_by_chart p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  intro k _ _ P p _ H N hN Z morphism_evaluation_at_points
  exact smooth_ker_composition p H N Z hN morphism_evaluation_at_points
    (smooth_ideal_sheaf_inductive_step p H N Z hN morphism_evaluation_at_points)

end ideal_sheaf_smooth_resolution

end
