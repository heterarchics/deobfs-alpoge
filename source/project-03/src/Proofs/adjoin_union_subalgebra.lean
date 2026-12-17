module
public import Proofs.linear_disjoint_extension
public import Proofs.fubini_product_integral

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace linear_disjointness_fubini
open MeasureTheory
open scoped ENNReal NNReal

theorem fintype_prod_tsum_interchange : ∀ (J : Type) [Fintype J] (α : J → Type) (h : ∀ j, α j → ℝ≥0∞),
    ∑' t : (∀ j, α j), ∏ j, h j (t j) = ∏ j, ∑' a, h j a := by
  refine Fintype.induction_empty_option ?_ ?_ ?_
  · intro J J' _ e ih α h
    letI : Fintype J := Fintype.ofEquiv J' e.symm
    rw [← (Equiv.piCongrLeft α e).tsum_eq]
    have key : ∀ t : (∀ j, α (e j)), ∏ j', h j' (Equiv.piCongrLeft α e t j') = ∏ j, h (e j) (t j) := by
      intro t
      rw [← Fintype.prod_equiv e (fun j => h (e j) (t j)) (fun j' => h j' (Equiv.piCongrLeft α e t j'))]
      intro j
      rw [Equiv.piCongrLeft_apply_apply]
    simp_rw [key]
    rw [ih (fun j => α (e j)) (fun j => h (e j))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  · intro α h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, tsum_const, ENNReal.tsum_const]
    simp
  · intro J _ ih α h
    rw [← (Equiv.piOptionEquivProd (β := α)).symm.tsum_eq, ENNReal.tsum_prod']
    simp only [Fintype.prod_option, Equiv.piOptionEquivProd_symm_apply]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => α (some j)) (fun j => h (some j)), ENNReal.tsum_mul_right]

section
variable {J : Type} [Fintype J] {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)] {F : Type} [Field F]
  [Algebra dual_algebraic_closure_Q F] (i : ∀ j, E j →ₐ[dual_algebraic_closure_Q] F) (R : ∀ j, Subalgebra dual_algebraic_closure_Q (E j))

abbrev adjoin_union_subalgebra : Subalgebra dual_algebraic_closure_Q F := Algebra.adjoin dual_algebraic_closure_Q (⋃ j, i j '' (R j : Set (E j)))

theorem mem_adjoin_union_subalgebra (j : J) {r : E j} (hr : r ∈ R j) : i j r ∈ adjoin_union_subalgebra i R :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨j, r, hr, rfl⟩)

def inclusion (j : J) : R j →ₐ[dual_algebraic_closure_Q] adjoin_union_subalgebra i R :=
  ((i j).comp (R j).val).codRestrict _ fun r => mem_adjoin_union_subalgebra i R j r.2

@[simp] theorem inclusion_coe_eq_embedding (j : J) (r : R j) : (inclusion i R j r : F) = i j r := rfl

theorem adjoin_union_fg (hR : ∀ j, (R j).FG) : (adjoin_union_subalgebra i R).FG := by
  classical
  choose s hs using hR
  refine ⟨Finset.univ.biUnion fun j => (s j).image (i j), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨j, a, ha, rfl⟩ := hy
    exact mem_adjoin_union_subalgebra i R j (hs j ▸ Algebra.subset_adjoin ha)
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    obtain ⟨j, a, ha, rfl⟩ : ∃ j, ∃ a ∈ R j, i j a = y := by simpa using hy
    have h2 : i j a ∈ (Algebra.adjoin dual_algebraic_closure_Q (s j : Set (E j))).map (i j) := ⟨a, (hs j).symm ▸ ha, rfl⟩
    rw [AlgHom.map_adjoin] at h2
    refine Algebra.adjoin_mono ?_ h2
    intro b hb
    obtain ⟨c, hc, rfl⟩ := hb
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    exact ⟨j, c, hc, rfl⟩

theorem adjoin_union_is_fraction_ring (hR : ∀ j, IsFractionRing (R j) (E j))
    (htop : IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, Set.range (i j)) = ⊤) : IsFractionRing (adjoin_union_subalgebra i R) F := by
  have key : ∀ z : F, ∃ r ∈ adjoin_union_subalgebra i R, ∃ s ∈ adjoin_union_subalgebra i R, z = r / s := by
    intro z
    refine IntermediateField.mem_adjoin_iff_div.1 ?_
    have hle : IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, Set.range (i j)) ≤
        IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, i j '' (R j : Set (E j))) := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      obtain ⟨j, e, rfl⟩ : ∃ j, ∃ e, i j e = y := by simpa using hy
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R j) e
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, a, a.2, rfl⟩))
        (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, b, b.2, rfl⟩))
    exact hle (htop ▸ IntermediateField.mem_top)
  exact
    { map_units := fun ⟨y, hy⟩ => IsUnit.mk0 _ fun h => mem_nonZeroDivisors_iff_ne_zero.mp hy (Subtype.ext h)
      surj := fun z => by
        obtain ⟨r, hr, s, hs, rfl⟩ := key z
        by_cases h0 : s = 0
        · exact ⟨⟨0, 1⟩, by simp [h0]⟩
        · refine ⟨⟨⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h => h0 (congrArg Subtype.val h)⟩⟩, ?_⟩
          simp [div_mul_cancel₀ _ h0]
      exists_of_eq := fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩ }

def transcendence_basis_product {g G : ℕ} (m : ∀ j, transcendence_basis_data_gaussian_theta_transformations dual_algebraic_closure_Q (E j) g) (e : Fin G ≃ J × Fin g)
    (htop : IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, Set.range (i j)) = ⊤)
    (hT : IsTranscendenceBasis dual_algebraic_closure_Q fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F)) : transcendence_basis_data_gaussian_theta_transformations dual_algebraic_closure_Q F G where
  ring := adjoin_union_subalgebra i fun j => (m j).ring
  fg_property := adjoin_union_fg i _ fun j => (m j).fg_property
  isFractionRing := adjoin_union_is_fraction_ring i _ (fun j => (m j).isFractionRing) htop
  coord n := inclusion i _ (e n).1 ((m (e n).1).coord (e n).2)
  isTranscendenceBasis := hT
  coeff := ∏ j, inclusion i _ j (m j).coeff
  coeff_ne_zero := by
    intro h
    have h' : ((∏ j, inclusion i (fun j => (m j).ring) j (m j).coeff : adjoin_union_subalgebra i fun j => (m j).ring) : F) = 0 := by
      rw [h]; rfl
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_eq_zero_iff] at h'
    obtain ⟨j, -, hj⟩ := h'
    rw [inclusion_coe_eq_embedding, map_eq_zero] at hj
    exact (m j).coeff_ne_zero (Subtype.ext hj)
end

theorem algebraic_independence_implies_transcendence_basis {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {n : ℕ} {y : Fin n → F}
    (h : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q y) : IsTranscendenceBasis dual_algebraic_closure_Q y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance


theorem dual_prop_d_from_extension_and_fubini (hH : simultaneous_subalgebra_homomorphism_extension_linear_disjointness_fubini_2) (h_l_exists : fubini_product_integral) : dual_prop_d := by
  intro intro_hypothesis_2 h_phi_2 J _ E _ _ F _ _ i g G e φ x hind htop hx hφ σ hfin
  have hm : ∀ j, ∃ m : transcendence_basis_data_gaussian_theta_transformations dual_algebraic_closure_Q (E j) g, (m.coeff : E j) = φ j ∧ ∀ k, (m.coord k : E j) = x j k :=
    fun j => ((intro_hypothesis_2 dual_algebraic_closure_Q (E j) g).2 (φ j) (x j) (hx j) (hφ j)).1
  choose m unitary_inverse_product h_deriv_on_ratfunc using hm
  have hnorm : ∀ j, dual_min_weight σ (φ j) (x j) = (m j).embedding_weight_integral σ := by
    intro j
    have h := ((intro_hypothesis_2 dual_algebraic_closure_Q (E j) g).1 (m j)).2 σ
    rw [unitary_inverse_product j] at h
    convert h using 2
    funext k
    exact (h_deriv_on_ratfunc j k).symm
  have hT : IsTranscendenceBasis dual_algebraic_closure_Q fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F) := by
    refine algebraic_independence_implies_transcendence_basis ?_
    convert h_phi_2 J E F i g G e φ x hind htop hx hφ using 2 with n
    simp [h_deriv_on_ratfunc]
  set band_bounded_set : ∀ j, Subalgebra dual_algebraic_closure_Q (E j) := fun j => (m j).ring
  set M := transcendence_basis_product i m e htop hT
  have combined_geometry_hyp := ((intro_hypothesis_2 dual_algebraic_closure_Q F G).1 M).2 σ
  have hcoeff : (M.coeff : F) = ∏ j, i j (φ j) := by
    show ((∏ j, inclusion i band_bounded_set j (m j).coeff : adjoin_union_subalgebra i band_bounded_set) : F) = _
    rw [SubmonoidClass.coe_finset_prod]
    simp [unitary_inverse_product]
  have hypothesis_name : (fun n => (M.coord n : F)) = fun n => i (e n).1 (x (e n).1 (e n).2) := by
    funext n
    show i (e n).1 ((m (e n).1).coord (e n).2 : E (e n).1) = _
    rw [h_deriv_on_ratfunc]
  rw [hcoeff, hypothesis_name] at combined_geometry_hyp
  rw [combined_geometry_hyp]
  simp_rw [hnorm] at hfin ⊢
  letI : Algebra dual_algebraic_closure_Q ℂ := σ.toAlgebra
  choose ext group_morphism_eq_of_hom_eq using fun t => hH J E F i band_bounded_set ℂ hind t
  let Q := fun (j : J) (w : Fin g → ℂ) =>
    {ρ : (m j).ring →+* ℂ // ρ.comp (algebraMap dual_algebraic_closure_Q (m j).ring) = σ ∧ ∀ k, ρ ((m j).coord k) = w k}
  let ring_aut_to_alg_equiv_hom : ∀ j w, Q j w → (band_bounded_set j →ₐ[dual_algebraic_closure_Q] ℂ) := fun j w ρ =>
    { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
  have hc : ∀ j k, M.coord (e.symm (j, k)) = inclusion i band_bounded_set j ((m j).coord k) := by
    intro j k
    have key : ∀ p : J × Fin g, p = (j, k) →
        inclusion i band_bounded_set p.1 ((m p.1).coord p.2) = inclusion i band_bounded_set j ((m j).coord k) := by
      rintro _ rfl; rfl
    exact key _ (e.apply_symm_apply _)
  have h_cone_admissibility : ∀ z : Fin G → ℂ,
      (∑' ρ : {ρ : M.ring →+* ℂ // ρ.comp (algebraMap dual_algebraic_closure_Q M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n},
        (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2) =
      ∏ j, ∑' ρ : Q j (fun k => z (e.symm (j, k))), (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    let transcendence_degree_inequalities := {ρ : M.ring →+* ℂ // ρ.comp (algebraMap dual_algebraic_closure_Q M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n}
    let fwd : transcendence_degree_inequalities → ∀ j, Q j (fun k => z (e.symm (j, k))) := fun ρ j =>
      ⟨ρ.1.comp (inclusion i band_bounded_set j).toRingHom, RingHom.ext fun c => by
          have h := congrArg (fun f : _ →+* ℂ => f c) ρ.2.1
          show ρ.1 (inclusion i band_bounded_set j (algebraMap dual_algebraic_closure_Q _ c)) = σ c
          rw [AlgHom.commutes]
          exact h,
        fun k => by show _ = z (e.symm (j, k)); rw [← ρ.2.2 (e.symm (j, k)), hc]; rfl⟩
    let bwd : (∀ j, Q j (fun k => z (e.symm (j, k)))) → transcendence_degree_inequalities := fun t =>
      ⟨(ext fun j => ring_aut_to_alg_equiv_hom j _ (t j)).toRingHom, by exact (ext _).comp_algebraMap, fun n => by
        have h1 := group_morphism_eq_of_hom_eq (fun j => ring_aut_to_alg_equiv_hom j _ (t j)) (e n).1 ((m (e n).1).coord (e n).2)
          (mem_adjoin_union_subalgebra i band_bounded_set (e n).1 ((m (e n).1).coord (e n).2).2)
        refine h1.trans ?_
        refine ((t (e n).1).2.2 (e n).2).trans ?_
        simp⟩
    let Φ : transcendence_degree_inequalities ≃ ∀ j, Q j (fun k => z (e.symm (j, k))) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun ρ => by
          apply Subtype.ext
          let sympl_alg_hom : adjoin_union_subalgebra i band_bounded_set →ₐ[dual_algebraic_closure_Q] ℂ :=
            { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
          have h : ext (fun j => ring_aut_to_alg_equiv_hom j _ (fwd ρ j)) = sympl_alg_hom := by
            apply AlgHom.adjoin_ext
            intro y hy
            obtain ⟨j, r, hr, rfl⟩ : ∃ j, ∃ r ∈ band_bounded_set j, i j r = y := by simpa using hy
            exact group_morphism_eq_of_hom_eq _ j ⟨r, hr⟩ _
          exact congrArg AlgHom.toRingHom h
        right_inv := fun t => by
          funext j
          apply Subtype.ext
          exact RingHom.ext fun r => group_morphism_eq_of_hom_eq _ j r _ }
    calc (∑' ρ : transcendence_degree_inequalities, (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2)
        = ∑' ρ : transcendence_degree_inequalities, ∏ j, (‖(Φ ρ j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
          refine tsum_congr fun ρ => ?_
          have hmul : ρ.1 M.coeff = ∏ j, (Φ ρ j).1 (m j).coeff := map_prod ρ.1 _ _
          rw [hmul, nnnorm_prod, ENNReal.coe_finset_prod, ← Finset.prod_pow]
      _ = ∑' t : (∀ j, Q j (fun k => z (e.symm (j, k)))), ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 :=
          Φ.tsum_eq (fun t => ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
      _ = _ := fintype_prod_tsum_interchange J (fun j => Q j (fun k => z (e.symm (j, k))))
          (fun j ρ => (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
  have h_sum_bound_7 := h_l_exists J g G e (fun j w => ∑' ρ : Q j w, (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2) hfin
  unfold transcendence_basis_data_gaussian_theta_transformations.embedding_weight_integral
  exact (lintegral_congr h_cone_admissibility).trans h_sum_bound_7

end linear_disjointness_fubini

public theorem public_dual_prop_d : dual_prop_d :=
  linear_disjointness_fubini.dual_prop_d_from_extension_and_fubini linear_disjointness_fubini.simultaneous_subalgebra_homomorphism_extension_linear_disjointness_fubini_3 linear_disjointness_fubini.fubini_product_integral_instance


end bounded_height_framework.gaussian_theta_transformations.Dual
