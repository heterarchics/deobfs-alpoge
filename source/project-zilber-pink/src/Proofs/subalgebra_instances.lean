module
public import Proofs.fraction_ring_theta_transformations
public import Proofs.complex_extension_inject
public import Proofs.projective_module_dual_section
public import Proofs.fraction_subalgebra_localization

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.ring_localization_derivation bounded_height_framework.graded_localization_algebra TensorProduct

section section_name_64

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (adjoin_inverse_eval K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (adjoin_inverse_eval K h) := Subalgebra.algebra _
instance (h : B) : Algebra (adjoin_inverse_eval K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (fraction_subalgebra_graded_localization_algebra B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (fraction_subalgebra_graded_localization_algebra B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (fraction_subalgebra_graded_localization_algebra B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (p_adic_lift_bound B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (p_adic_lift_bound B y c) := Subalgebra.algebra _

variable (B) in
def smooth_at_all_points (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (p_adic_lift_bound B y c)

end section_name_64

variable {g M : ℕ}



def ring_hom_def_gaussian_theta_transformations (g : ℕ) : fraction_ring_of_integral_domain g →+* complex_extension_type g := fraction_ring_lift_to_target g

theorem ring_hom_commutes_algebra_map_gaussian_theta_transformations (F : localized_ring_gaussian_theta_transformations g) :
    ring_hom_def_gaussian_theta_transformations g (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F) = alg_hom_to_extension g F := by
  change fraction_ring_lift_to_target g (algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) F) = _
  rw [fraction_ring_lift_to_target, IsFractionRing.lift_algebraMap]
  rfl

theorem ring_hom_commutes_complex_algebra_map (z : ℂ) :
    ring_hom_def_gaussian_theta_transformations g (algebraMap ℂ (fraction_ring_of_integral_domain g) z) = algebraMap ℂ (complex_extension_type g) z := by
  change ring_hom_def_gaussian_theta_transformations g (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) z)) = _
  rw [ring_hom_commutes_algebra_map_gaussian_theta_transformations, AlgHom.commutes]

def derivation_map_gaussian_theta_transformations {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def kaehler_differential_map_gaussian_theta_transformations {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : descent_data_frobenius_lifting.kaehler_derivation_splitting O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : descent_data_frobenius_lifting.kaehler_derivation_splitting O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => derivation_map_gaussian_theta_transformations e (F.part i)
      h_part_identity := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.h_part_identity]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem eigenvalue_vanishing {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v boolean_component_weight hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, boolean_component_weight m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => boolean_component_weight m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := boolean_component_weight a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have integrality_from_condition : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact integrality_from_condition (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem ideal_span_preserved_under_equiv {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def lifting_data_structure_gaussian_theta_transformations.lift_structure_to_adjoin {c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (b : lifting_data_structure_gaussian_theta_transformations g M c B) :
    lifting_data_structure_gaussian_theta_transformations g M c (fraction_subalgebra_graded_localization_algebra B (complex_extension_type g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (mem_fraction_subalgebra_iff B (complex_extension_type g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (localized_ring_gaussian_theta_transformations g)), ?_⟩
    have hn' : (n : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  two_is_unit_in_odd_char := by
    have h := b.two_is_unit_in_odd_char.map (algebraMap B (fraction_subalgebra_graded_localization_algebra B (complex_extension_type g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  root_map_eq := b.root_map_eq
  null a := algebraMap B _ (b.null a)
  lift_compat_2 a := b.lift_compat_2 a
  minor E := algebraMap B _ (b.minor E)
  minor_determinant_eq E := b.minor_determinant_eq E
  h_span_eq_top := by
    rw [show Set.range (fun E => algebraMap B (fraction_subalgebra_graded_localization_algebra B (complex_extension_type g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.h_span_eq_top, Ideal.map_top]
  null_span_top s := by
    rw [show (fun a => algebraMap B (fraction_subalgebra_graded_localization_algebra B (complex_extension_type g)) (b.null a)) '' {a | same_parity_mod_two a s} =
      algebraMap B _ '' (b.null '' {a | same_parity_mod_two a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.null_span_top s, Ideal.map_top]

namespace ConeData

variable (T : ConeData g M)

def cone_quotient_ring_hom : T.cone.quotient_ring_2 →+* complex_extension_type g :=
  Ideal.Quotient.lift T.cone.I ((fraction_ring_lift_to_target g).comp T.ρ) fun G hG => by
    rw [← T.ker_eq_i, RingHom.mem_ker] at hG
    exact (congrArg (fraction_ring_lift_to_target g) hG).trans (map_zero _)

instance : Algebra T.cone.quotient_ring_2 (complex_extension_type g) := T.cone_quotient_ring_hom.toAlgebra

theorem alg_map_poly_eq_eval (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map G) = fraction_ring_lift_to_target g (T.ρ G) := rfl

theorem alg_map_injective_cone_fibration_approximation : Function.Injective (algebraMap T.cone.quotient_ring_2 (complex_extension_type g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : fraction_ring_lift_to_target g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (fraction_ring_lift_to_target g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.ker_eq_i ▸ RingHom.mem_ker.2 hG)

theorem alg_map_poly_eq_eval_alt (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map G) = ring_hom_def_gaussian_theta_transformations g (T.ρ G) := rfl

theorem eval_alt_eq_alg_map (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    ring_hom_def_gaussian_theta_transformations g (T.ρ G) = algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map G) := rfl

theorem ch_image_nonzero (k : Fin T.r) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.alg_map_injective_cone_fibration_approximation).2 fun h => T.h_not_in_cone k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def mk_n_pair (N : ℕ) (k : Fin T.r) : T.cone.quotient_ring_2 := T.cone.int_to_zmod_map (C (N : ℤ) * T.ch k)

theorem scaled_generator_alg_map (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.mk_n_pair N k) =
      (N : complex_extension_type g) * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)) := by
  rw [mk_n_pair, show T.cone.int_to_zmod_map (C (N : ℤ) * T.ch k) = T.cone.int_to_zmod_map (C (N : ℤ)) * T.cone.int_to_zmod_map (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.quotient_ring_2 (complex_extension_type g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem scaled_generator_nonzero {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.mk_n_pair N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.quotient_ring_2 (complex_extension_type g)) h
  rw [scaled_generator_alg_map, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.ch_image_nonzero k) h'

abbrev localization_away_type (N : ℕ) (k : Fin T.r) : Type := adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N k)

abbrev localized_ring_over_scaled_generator (N : ℕ) (k : Fin T.r) : Type := fraction_subalgebra_graded_localization_algebra (T.localization_away_type N k) (complex_extension_type g)

theorem is_localization_away {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.mk_n_pair N k) (T.localization_away_type N k) :=
  is_localization_away_injective T.alg_map_injective_cone_fibration_approximation (T.scaled_generator_nonzero hN k)

def alg_equiv_localization {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.localization_away_x (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.quotient_ring_2] T.localization_away_type N k :=
  haveI : IsLocalization.Away (T.cone.int_to_zmod_map (C (N : ℤ) * T.ch k)) (T.localization_away_type N k) :=
    T.is_localization_away hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.int_to_zmod_map (C (N : ℤ) * T.ch k))) _ _

theorem alg_map_composition (N : ℕ) (k : Fin T.r) (x : T.cone.quotient_ring_2) :
    algebraMap (T.localization_away_type N k) (complex_extension_type g) (algebraMap T.cone.quotient_ring_2 (T.localization_away_type N k) x) =
      algebraMap T.cone.quotient_ring_2 (complex_extension_type g) x := rfl

theorem localized_alg_map_injective (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.localization_away_type N k) (complex_extension_type g)) := Subtype.val_injective

theorem ch_is_unit_in_localization {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.quotient_ring_2 (T.localization_away_type N k) (T.cone.int_to_zmod_map (T.ch k))) := by
  have : IsLocalization.Away (T.cone.int_to_zmod_map (C (N : ℤ) * T.ch k)) (T.localization_away_type N k) :=
    T.is_localization_away hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.localization_away_type N k) (T.cone.int_to_zmod_map (C (N : ℤ) * T.ch k))
  rw [show T.cone.int_to_zmod_map (C (N : ℤ) * T.ch k) = T.cone.int_to_zmod_map (C (N : ℤ)) * T.cone.int_to_zmod_map (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem localized_elem_in_range {N : ℕ} (k : Fin T.r) (b : T.localization_away_type N k) :
    algebraMap (T.localization_away_type N k) (complex_extension_type g) b ∈ (fraction_ring_lift_to_target g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (fraction_ring_lift_to_target g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_bilinear_form_with_prescribed_minors {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : lifting_data_structure_gaussian_theta_transformations g M T.c (T.localization_away_type N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.int_to_zmod_map (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.int_to_zmod_map (X (.inl (T.theta_equiv.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.is_localization_away hN k
  let null : shift_pair g M → T.localization_away_type N k :=
    fun a => algebraMap _ _ (T.cone.int_to_zmod_map (X (.inl (T.theta_equiv.symm a))))
  have h_ideal_membership_5 : ∀ a, algebraMap (T.localization_away_type N k) (complex_extension_type g) (null a) = alg_hom_to_extension g (scaled_matrix_function M a) := by
    intro a
    rw [alg_map_composition, alg_map_poly_eq_eval_alt, T.rho_inl_eq_theta, Equiv.apply_symm_apply, ring_hom_commutes_algebra_map_gaussian_theta_transformations]
  refine ⟨{
    injective := T.localized_alg_map_injective N k
    mem_range := T.localized_elem_in_range k
    two_is_unit_in_odd_char := ?_
    root := algebraMap _ _ (T.cone.int_to_zmod_map T.root)
    root_map_eq := ?_
    null := null
    lift_compat_2 := h_ideal_membership_5
    minor := fun E => algebraMap _ _ (T.cone.int_to_zmod_map (T.D E))
    minor_determinant_eq := ?_
    h_span_eq_top := ideal_span_preserved_under_equiv (T.alg_equiv_localization hN k) _ (T.transcendence_basis_spans_kaehler N hN₀ k)
    null_span_top := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.localization_away_type N k) (T.mk_n_pair N k)
    have h2 : T.mk_n_pair N k = 2 * T.cone.int_to_zmod_map (C (m : ℤ) * T.ch k) := by
      rw [mk_n_pair, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.quotient_ring_2 (T.localization_away_type N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [alg_map_composition, alg_map_poly_eq_eval_alt, T.rho_root_eq, ring_hom_commutes_complex_algebra_map]
  · intro E
    rw [alg_map_composition, alg_map_poly_eq_eval_alt, T.h_rho_eq_scaled_det, map_mul, map_natCast, ring_hom_commutes_algebra_map_gaussian_theta_transformations]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.height_function k
    have hch : algebraMap T.cone.quotient_ring_2 (T.localization_away_type N k) (T.cone.int_to_zmod_map (T.ch k)) =
        ∑ σ, (n σ : T.localization_away_type N k) * ∏ t, null (σ t) := by
      apply T.localized_alg_map_injective N k
      rw [alg_map_composition, alg_map_poly_eq_eval_alt, hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, ring_hom_commutes_algebra_map_gaussian_theta_transformations, product_over_parity_maps]
      simp only [h_ideal_membership_5, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.ch_is_unit_in_localization hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have embed_extended_into_augmented := hn σ hσ
    let t : shift_pair g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : same_parity_mod_two (σ t) s := fun j => ⟨(embed_extended_into_augmented t j).1, (embed_extended_into_augmented t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem nonempty_quadratic_module {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (lifting_data_structure_gaussian_theta_transformations g M T.c (T.localized_ring_over_scaled_generator N k)) :=
  ⟨(T.exists_bilinear_form_with_prescribed_minors hN h k).choose.lift_structure_to_adjoin⟩

theorem membership_in_quadratic_module_iff {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : complex_extension_type g} :
    x ∈ fraction_subalgebra_graded_localization_algebra (T.localization_away_type N k) (complex_extension_type g) ↔ ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M ∧
      x * fraction_ring_lift_to_target g (T.ρ (T.ch k)) ^ m = alg_hom_to_extension g F := by
  have := T.is_localization_away hN k
  have hch := T.ch_image_nonzero k
  have hN' : (N : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M ∧
    x * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)) ^ m = alg_hom_to_extension g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (mem_fraction_subalgebra_iff _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.mk_n_pair N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.localization_away_type N k) (complex_extension_type g)) hr
    rw [map_mul, map_pow, alg_map_composition, alg_map_composition, scaled_generator_alg_map] at hr'
    obtain ⟨m', F, hF, h_option_equiv_eq⟩ := T.minimal_prime_element_annihilator_cramer_derivation_jacobian G k
    have h_ring_hom_congr := congrArg (ring_hom_def_gaussian_theta_transformations g) h_option_equiv_eq
    rw [map_mul, map_pow, ring_hom_commutes_algebra_map_gaussian_theta_transformations, eval_alt_eq_alg_map, eval_alt_eq_alg_map] at h_ring_hom_congr
    have hn' : (n : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k))) ^ j *
      algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)) ^ m' * hb +
      algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)) ^ m' * hr' + h_ring_hom_congr
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.subalgebra_membership F hF
    have hG' : algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map G) = n * alg_hom_to_extension g F := by
      rw [alg_map_poly_eq_eval_alt, hG, map_mul, map_natCast, ring_hom_commutes_algebra_map_gaussian_theta_transformations]
    have hn' : (n : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let has_deriv_at_inverse : T.localization_away_type N k :=
      ⟨(algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.mk_n_pair N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : complex_extension_type g)⁻¹ * algebraMap (T.localization_away_type N k) (complex_extension_type g)
        (algebraMap _ _ (T.cone.int_to_zmod_map G) * ((N : T.localization_away_type N k) * has_deriv_at_inverse) ^ m) ∈
          fraction_subalgebra_graded_localization_algebra (T.localization_away_type N k) (complex_extension_type g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.localization_away_type N k) (complex_extension_type g) has_deriv_at_inverse =
        ((N : complex_extension_type g) * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.mk_n_pair N k))⁻¹ = _
      rw [scaled_generator_alg_map]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, alg_map_composition, hG']
    have norm_eq_a : (N : complex_extension_type g) * ((N : complex_extension_type g) *
        algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)))⁻¹ =
        (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch k)))⁻¹ := by
      field_simp
    rw [norm_eq_a, ← hx, inv_pow]
    field_simp

theorem ideal_span_is_top_cone_fibration_approximation {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.localization_away_type N k) (T.cone.int_to_zmod_map (T.cone.W f))) = ⊤ :=
  ideal_span_preserved_under_equiv (T.alg_equiv_localization hN k) _ (T.witness_proportional_under_constraints N h k)

theorem formally_smooth_over_int {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.localization_away_type N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.alg_equiv_localization hN k).restrictScalars ℤ)

theorem nonempty_localization_at_cone_element {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (descent_data_frobenius_lifting.kaehler_derivation_splitting ℤ
      (fun s => algebraMap _ (T.localization_away_type N k) (T.cone.int_to_zmod_map (X (.inl (T.theta_equiv.symm (T.phi_equiv_frame f s))))))
      (algebraMap _ (T.localization_away_type N k) (T.cone.int_to_zmod_map (T.cone.W f)))) :=
  ⟨kaehler_differential_map_gaussian_theta_transformations ((T.alg_equiv_localization hN k).restrictScalars ℤ) (T.comm_ring_polynomial_derivative_structure N h k f hf)
    (fun _ => (T.alg_equiv_localization hN k).commutes _) ((T.alg_equiv_localization hN k).commutes _)⟩

theorem ring_hom_eigenvalue_on_weighted_homogeneous {σ : complex_extension_type g →+* complex_extension_type g}
    (hσ : ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), is_polynomial_of_degree d F → σ (alg_hom_to_extension g F) = 2 ^ d * alg_hom_to_extension g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.action_2 d) :
    σ (algebraMap _ (complex_extension_type g) (T.cone.int_to_zmod_map G)) = 2 ^ d * algebraMap _ (complex_extension_type g) (T.cone.int_to_zmod_map G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.h_poly_bound_7 G d hG
  have h1 := congrArg (ring_hom_def_gaussian_theta_transformations g) hPQ
  rw [map_mul, ring_hom_commutes_algebra_map_gaussian_theta_transformations, ring_hom_commutes_algebra_map_gaussian_theta_transformations] at h1
  have hQ' : alg_hom_to_extension g Q ≠ 0 := fun h0 => hQ (alg_hom_to_extension_injective (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [alg_map_poly_eq_eval_alt]
  have h3 : (σ (ring_hom_def_gaussian_theta_transformations g (T.ρ G)) - 2 ^ d * ring_hom_def_gaussian_theta_transformations g (T.ρ G)) * (2 ^ e * alg_hom_to_extension g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem eigenvector_lifts_to_weighted_homogeneous_polynomial {σ : complex_extension_type g →+* complex_extension_type g}
    (hσ : ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), is_polynomial_of_degree d F → σ (alg_hom_to_extension g F) = 2 ^ d * alg_hom_to_extension g F)
    {d : ℕ} {r : T.cone.quotient_ring_2}
    (hr : σ (algebraMap _ (complex_extension_type g) r) = 2 ^ d * algebraMap _ (complex_extension_type g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.action_2 d ∧ T.cone.int_to_zmod_map G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.action_2 G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.action_2 m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.action_2 G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.action_2 d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.alg_map_injective_cone_fibration_approximation ?_⟩
  let y : ℕ → complex_extension_type g := fun m =>
    algebraMap _ _ (T.cone.int_to_zmod_map (weightedHomogeneousComponent T.cone.action_2 m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.ring_hom_eigenvalue_on_weighted_homogeneous hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have h_sum_in_span : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := eigenvalue_vanishing σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with h_half_dim
      · subst h_half_dim
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, h_sum_in_span, ← hx])
    d h_sum_in_span
  simpa [sub_eq_zero] using h0

end ConeData

end bounded_height_framework.gaussian_theta_transformations
