import Proofs.etale_point_height_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski

namespace linear_independence_embeddings

def power_series_to_dual_number_ring_hom (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext <;> simp [PowerSeries.coeff_one_mul, MulOpposite.smul_eq_mul_unop]
    ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem power_series_to_dual_number_formula {L : Type} [CommRing L] (f : PowerSeries L) :
    power_series_to_dual_number_ring_hom L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
      DualNumber.eps * TrivSqZeroExt.inl (PowerSeries.coeff 1 f) := by
  ext <;> simp [power_series_to_dual_number_ring_hom]

theorem product_expansion_with_nilpotent {S ι : Type} [CommRing S] [DecidableEq ι] (e : S) (he : e * e = 0)
    (a b : ι → S)
    (s : Finset ι) :
    ∏ i ∈ s, (X - C (a i + e * b i)) =
      ∏ i ∈ s, (X - C (a i)) - C e * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h_prod_bound : ∀ i ∈ s, C (b i) * ∏ j ∈ (insert k s).erase i, (X - C (a j)) =
        (X - C (a k)) * (C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hik.symm,
          Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    have hC : C e * C e = (0 : S[X]) := by rw [← C_mul, he, C_0]
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, ih,
        Finset.erase_insert hk,
      Finset.sum_congr rfl h_prod_bound, ← Finset.mul_sum, C_add, C_mul]
    linear_combination (C (b k) * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) * hC

theorem coeff_one_of_mapped_product {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} (u : Fin d → k)
    (γ : Fin d → PowerSeries k) (hγ : ∀ l, PowerSeries.coeff 1 (γ l) = u l)
    (η : Fin d → PowerSeries L)
    (x z : Fin d → L) (hx : ∀ i, PowerSeries.coeff 0 (η i) = x i)
    (hz : ∀ i, PowerSeries.coeff 1 (η i) = z i)
    (h : monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)))
    (l : Fin d) :
    algebraMap k L (u l) = -(∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff l := by
  have h2 := congrArg (fun P => ((P.map (power_series_to_dual_number_ring_hom L)).coeff l).snd) h
  have hR : (∏ i, (X - C (η i))).map (power_series_to_dual_number_ring_hom L) =
      (∏ i, (X - C (x i))).map (TrivSqZeroExt.inlHom L L) - C DualNumber.eps *
        (∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).map
            (TrivSqZeroExt.inlHom L L) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, power_series_to_dual_number_formula, hx, hz]
    rw [product_expansion_with_nilpotent _ DualNumber.eps_mul_eps]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]
  have hL : (((monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap k L) (γ l))).map
      (power_series_to_dual_number_ring_hom L)).coeff l).snd =
      algebraMap k L (u l) := by
    simp only [monic_poly_from_coeffs_hensel_lift_main_2, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
        Polynomial.map_mul,
      map_C, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp [l.isLt.ne, power_series_to_dual_number_ring_hom, hγ, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
  simp only [hR, hL] at h2
  rw [h2]
  simp [coeff_sub, coeff_C_mul, coeff_map, TrivSqZeroExt.fst_sum]

theorem linear_independent_via (hA : power_series_factorization_lift_field_jacobian_criterion_main_3) {k F L : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L] {d s : ℕ} (x₀ : F)
    (σ : Fin d ≃ (F →ₐ[k] L)) (v : Matrix (Fin s) (Fin d) k) (hd : Module.finrank k F = d)
    (boolean_component_weight : LinearIndependent k v.row) (h_intro_b : ∀ b, ∃ γ, power_series_initial_conditions (charpoly_coeff_vector k d x₀) (v b) γ) :
    LinearIndependent k (fun b => ratio_mod_p x₀ (v b)) := by
  have fiber_product_construction : ∀ b l, algebraMap k L (v b l) = -(∑ i, C (σ i (ratio_mod_p x₀ (v b))) *
      ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
    intro b l
    obtain ⟨γ, hγ⟩ := h_intro_b b
    obtain ⟨η, hη, eta_bound⟩ := hA k F L d x₀ σ (v b) γ hd hγ
    exact coeff_one_of_mapped_product (v b) γ (fun l => (hγ.1 l).2) η _ _ (fun i => (eta_bound i).1)
        (fun i => (eta_bound i).2) hη l
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hσ : ∀ i, ∑ b, algebraMap k L (g b) * σ i (ratio_mod_p x₀ (v b)) = 0 := by
    intro i
    have := congrArg (σ i) hg
    simpa [map_sum, map_smul, Algebra.smul_def] using this
  have height_bound_bilinear : ∑ b, g b • v.row b = 0 := by
    funext l
    have hl : algebraMap k L (∑ b, g b * v b l) = 0 := by
      simp_rw [map_sum, map_mul, fiber_product_construction]
      calc ∑ b, algebraMap k L (g b) * -(∑ i, C (σ i (ratio_mod_p x₀ (v b))) *
            ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l
          = -∑ i, (∑ b, algebraMap k L (g b) * σ i (ratio_mod_p x₀ (v b))) *
              (∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
            simp only [Polynomial.finsetSum_coeff, coeff_C_mul, Finset.mul_sum, Finset.sum_mul,
                mul_neg,
              Finset.sum_neg_distrib, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hσ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective).mp hl
  exact Fintype.linearIndependent_iff.mp boolean_component_weight g height_bound_bilinear

theorem embeddings_of_basis_linear_independent {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) {T : Type} [Fintype T]
    (B : Module.Basis T k F) : LinearIndependent L (Matrix.of fun t i => σ i (B t)).row := by
  set N : Matrix T (Fin d) L := Matrix.of fun t i => σ i (B t)
  have hD : LinearIndependent L (fun i => ((σ i : F →ₐ[k] L) : F → L)) :=
    (linearIndependent_monoidHom F L).comp (fun i => ((σ i).toRingHom.toMonoidHom : F →* L))
      (fun i j hij => σ.injective (AlgHom.ext fun x => DFunLike.congr_fun hij x))
  have hcols : LinearIndependent L N.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hD c ?_
    have h_linear_map_2 : (∑ i, c i • (σ i).toLinearMap : F →ₗ[k] L) = 0 := B.ext fun t => by
      simpa [N, Matrix.col] using congrFun hc t
    funext x
    simpa using LinearMap.congr_fun h_linear_map_2 x
  have hrank : N.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, (Module.finrank_eq_card_basis B).symm.trans hd]
  show d = Module.finrank L (Submodule.span L (Set.range N.row))
  rw [← Matrix.rank_eq_finrank_span_row, hrank]

theorem embeddings_of_independent_set_linear_independent {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] [Field L]
    [Algebra k L] {d s : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) (y : Fin s → F)
    (hy : LinearIndependent k y) : LinearIndependent L (Matrix.of fun b i => σ i (y b)).row := by
  have hs := hy.linearIndepOn_id
  let B := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have h := embeddings_of_basis_linear_independent σ hd B
  have hsub : ∀ b, y b ∈ hs.extend (Set.subset_univ _) :=
      fun b => Module.Basis.subset_extend hs ⟨b, rfl⟩
  have := h.comp (fun b => ⟨y b, hsub b⟩) (fun b b' h_place_height_2 => hy.injective (congrArg Subtype.val h_place_height_2))
  convert this using 1
  funext b i
  simp only [B, Module.Basis.coe_extend]
  rfl

theorem matrix_rank_factorization {L : Type} [Field L] {s : ℕ} {n : Type} [Fintype n]
    (M : Matrix (Fin s) n L)
    (hM : LinearIndependent L M.row) : ∃ A : Fin s → n,
        (Matrix.of fun b a => M b (A a)).det ≠ 0 := by
  have hrank : Module.finrank L (Submodule.span L (Set.range M.col)) = s := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hM,
      Fintype.card_fin]
  have htop : Submodule.span L (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' L M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    have := finrank_span_eq_card hli
    rw [h_deformation, htop, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent L (Matrix.of fun b j => M b ((a ∘ e.symm) j)).col :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

theorem is_linear {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {d : ℕ} (x₀ : F) {ι : Type}
    [Fintype ι] (c : ι → k) (w : ι → Fin d → k) :
    ratio_mod_p x₀ (∑ b, c b • w b) = ∑ b, algebraMap k F (c b) * ratio_mod_p x₀ (w b) := by
  have key : ∀ μ : ℕ, aeval x₀ (hasseDeriv μ (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ))) =
      ∑ b, algebraMap k F (c b) * aeval x₀
          (hasseDeriv μ (∑ i : Fin d, C (w b i) * X ^ (i : ℕ))) := by
    intro μ
    have hsum : (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ)) =
        ∑ b, c b • ∑ i : Fin d, C (w b i) * X ^ (i : ℕ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, C_mul, Finset.smul_sum,
          smul_eq_C_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.map_smul, map_smul, Algebra.smul_def]
  simp only [ratio_mod_p, key]
  simp [Finset.sum_div, neg_div, mul_div_assoc, Finset.sum_neg_distrib]

theorem matrix_commutation {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L] [Algebra k L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (C : Matrix (Fin s) (Fin s) k)
    (v : Matrix (Fin s) (Fin d) k) :
    (Matrix.of fun b a => ψ a (ratio_mod_p x₀ ((C * v) b))) =
      C.map (algebraMap k L) * Matrix.of fun b a => ψ a (ratio_mod_p x₀ (v b)) := by
  ext b a
  have height_bound_bilinear : (C * v) b = ∑ b', C b b' • v b' := by
    funext l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [height_bound_bilinear, is_linear x₀ (fun b' => C b b') (fun b' => v b'), map_sum]
  exact Finset.sum_congr rfl fun b' _ => by rw [map_mul, AlgHom.commutes]

end linear_independence_embeddings

open linear_independence_embeddings in
theorem main_theorem_12 : linear_independence_embeddings := by
  intro hA k F _ _ _ _ _ d s x₀ v hd boolean_component_weight h_intro_b
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  let σ : Fin d ≃ (F →ₐ[k] AlgebraicClosure F) :=
    (Fintype.equivFinOfCardEq ((AlgHom.card k F (AlgebraicClosure F)).trans hd)).symm
  have hy := linear_independent_via hA x₀ σ v hd boolean_component_weight h_intro_b
  obtain ⟨A, h_poly_coeff_nonneg⟩ := matrix_rank_factorization _ (embeddings_of_independent_set_linear_independent σ hd _ hy)
  let E := IntermediateField.normalClosure k F (AlgebraicClosure F)
  have : NumberField E := NumberField.of_module_finite k E
  let ψ : Fin s → F →ₐ[k] E := fun a =>
    (σ (A a)).codRestrict E.toSubalgebra fun x => AlgHom.fieldRange_le_normalClosure _ ⟨x, rfl⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, ψ, ?_, fun C => ?_⟩
  · intro h0
    apply h_poly_coeff_nonneg
    have := congrArg (algebraMap E (AlgebraicClosure F)) h0
    rw [RingHom.map_det, map_zero] at this
    convert this using 2
    ext b a
    rfl
  · rw [matrix_commutation, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField IsDedekindDomain Module

namespace place_restriction_ramification

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def finite_place_under (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

variable (K) in
def finite_place_correspondence_holds (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (finite_place_under K w)

variable (K) in
def ramification_inertia_product_place_restriction_ramification (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

instance lies_over_under_restriction (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (finite_place_under K w).asIdeal := ⟨rfl⟩

theorem ramification_inertia_product_positive_place_restriction_ramification (w : FinitePlace L) : 0 < ramification_inertia_product_place_restriction_ramification K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem finite_place_of_algebra_map (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = finite_place_correspondence_holds K w x ^ ramification_inertia_product_place_restriction_ramification K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      (finite_place_under K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem finite_place_lies_over_iff_ideal (w : FinitePlace L) (v : FinitePlace K) :
    finite_place_correspondence_holds K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [finite_place_correspondence_holds, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold finite_place_correspondence_holds
    congr 1
    ext1
    exact h

theorem finite_places_over_v_bijection (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | finite_place_correspondence_holds K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((finite_place_lies_over_iff_ideal w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change finite_place_correspondence_holds K _ = v
      rw [finite_place_lies_over_iff_ideal, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]

theorem places_above_finite_is_finite (v : FinitePlace K) :
    {w : FinitePlace L | finite_place_correspondence_holds K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset
      (finite_places_over_v_bijection v).mapsTo.image_subset)
    (finite_places_over_v_bijection v).injOn

theorem sum_of_ramification_indices_equals_degree (v : FinitePlace K) :
    ∑ w ∈ (places_above_finite_is_finite (L := L) v).toFinset, ramification_inertia_product_place_restriction_ramification K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := ramification_inertia_product_place_restriction_ramification K)
        (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (finite_places_over_v_bijection v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]

omit [NumberField K] [NumberField L] in
theorem infinite_place_comap_iff_lies_over (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v

theorem finsum_const_eq_ncard_mul_place_restriction_ramification {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c =
    s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

theorem sum_infinite_place_multiplicity_above (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) =
        finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact infinite_place_comap_iff_lies_over w v
  have h_diff_det_hyp : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl h_diff_det_hyp, finsum_mem_congr rfl hunr,
    finsum_const_eq_ncard_mul_place_restriction_ramification, finsum_const_eq_ncard_mul_place_restriction_ramification]
  rcases v.isReal_or_isComplex with boolean_component_weight | boolean_component_weight
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [boolean_component_weight.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 boolean_component_weight
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, boolean_component_weight.mult_eq_two, hk]
    simp

theorem sum_infinite_place_multiplicity_change_of_variables (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), sum_infinite_place_multiplicity_above]
  ring

end place_restriction_ramification

open place_restriction_ramification in
theorem place_extension_degree_formula_field_jacobian_criterion_main_3 : place_restriction_ramification := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have h_aux : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨finite_place_correspondence_holds K, ramification_inertia_product_place_restriction_ramification K, fun W => ⟨ramification_inertia_product_positive_place_restriction_ramification W, finite_place_of_algebra_map W⟩, fun w => ?_⟩,
      fun f => ?_⟩
  · classical
    refine ⟨(places_above_finite_is_finite (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sum_of_ramification_indices_equals_degree, h_aux]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L,
        (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [sum_infinite_place_multiplicity_change_of_variables, ← mul_assoc, ← Nat.cast_mul, h_aux]

end bounded_height_framework.field_jacobian_criterion_main

end
