module
public import Proofs.dual_number_tangent_space

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.addition_law_exists
open MvPolynomial TrivSqZeroExt

section Thickening
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

scoped instance : Module Aᵐᵒᵖ Ω[A⁄k] := Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom

scoped instance : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ => rfl⟩

scoped instance : SMulCommClass A Aᵐᵒᵖ Ω[A⁄k] := ⟨fun a b m => smul_comm a b.unop m⟩

scoped instance : IsScalarTower k Aᵐᵒᵖ Ω[A⁄k] := ⟨fun c a m => smul_assoc c a.unop m⟩

def alg_hom_to_triv_sq_zero_ext_dual_number_tangent_space : A →ₐ[k] TrivSqZeroExt A Ω[A⁄k] where
  toFun t := inl t + inr (KaehlerDifferential.D k A t)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem alg_hom_to_triv_sq_zero_ext_apply (t : A) : alg_hom_to_triv_sq_zero_ext_dual_number_tangent_space (k := k) t = inl t + inr (KaehlerDifferential.D k A t) := rfl

variable {R : Type} [CommRing R] [Algebra k R] (φ : A →ₐ[k] DualNumber R)

abbrev algebra_onto_R : Algebra A R := ((fstHom k R R).comp φ).toRingHom.toAlgebra

def modified_derivation : letI := algebra_onto_R φ; Derivation k A R :=
  letI := algebra_onto_R φ
  Derivation.mk' { toFun := fun t => (φ t).snd
                   map_add' := fun a b => by rw [map_add, snd_add]
                   map_smul' := fun c a => by rw [map_smul, snd_smul]; rfl }
    fun a b => by
      change (φ (a * b)).snd = (φ a).fst * (φ b).snd + (φ b).fst * (φ a).snd
      rw [map_mul, snd_mul]; simp [mul_comm]

def lift_to_add_monoid_hom : Ω[A⁄k] →+ R :=
  letI := algebra_onto_R φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  (Derivation.liftKaehlerDifferential (modified_derivation φ)).toAddMonoidHom

theorem lift_maps_D (t : A) : lift_to_add_monoid_hom φ (KaehlerDifferential.D k A t) = (φ t).snd := by
  letI := algebra_onto_R φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact Derivation.liftKaehlerDifferential_comp_D (modified_derivation φ) t

theorem lift_smul_eq (a : A) (w : Ω[A⁄k]) : lift_to_add_monoid_hom φ (a • w) = (φ a).fst * lift_to_add_monoid_hom φ w := by
  letI := algebra_onto_R φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact (Derivation.liftKaehlerDifferential (modified_derivation φ)).map_smul a w

def alg_hom_to_dual_number : TrivSqZeroExt A Ω[A⁄k] →ₐ[k] DualNumber R where
  toFun w := inl (φ w.fst).fst + inr (lift_to_add_monoid_hom φ w.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [lift_smul_eq] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem alg_hom_to_dual_number_comp (t : A) : alg_hom_to_dual_number φ (alg_hom_to_triv_sq_zero_ext_dual_number_tangent_space t) = φ t := by
  ext <;> simp [alg_hom_to_dual_number, alg_hom_to_triv_sq_zero_ext_apply, lift_maps_D]

theorem alg_hom_to_dual_number_inl (t : A) : alg_hom_to_dual_number φ (inl t) = inl (φ t).fst := by
  ext <;> simp [alg_hom_to_dual_number]

theorem kahler_diff_in_span_of_adjoin {n : Type} (u : n → A) (hu : ∀ t, t ∈ Algebra.adjoin k (Set.range u)) (w : Ω[A⁄k]) :
    w ∈ Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
  have key : ∀ t : A, KaehlerDifferential.D k A t ∈
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
    intro t
    induction hu t using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact Submodule.subset_span ⟨l, rfl⟩
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have h : Submodule.span A (Set.range (KaehlerDifferential.D k A)) ≤
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) :=
    Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact key t)
  rw [KaehlerDifferential.span_range_derivation] at h
  exact h Submodule.mem_top

end Thickening

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)

theorem exists_equiv_data {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.solution_point_data (0 : T.tree_truncation_data k) o e) {b : Fin (r + 1)}
    (hb : T.good_parametrization_structure b) :
    ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.tree_truncation_data (DualNumber R)),
        T.solution_point_data P b (fun l => inl (x l) + inr (y l)) → T.solution_point_data Q b (fun l => inl (x l)) →
        T.solution_point_data (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let u : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X l)
  have main_conjunction_third_group_holds : ∀ p, aeval u p = Ideal.Quotient.mk J p := fun p => by
    have h := aeval_commutes_alg_hom (Ideal.Quotient.mkₐ k J) X p
    rw [aeval_X_left_apply] at h
    exact h
  have select_local_pick_structure : u b = 1 := by
    show Ideal.Quotient.mk J (X b) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h_aeval_zero_20 : ∀ i, aeval u (ρ i) = 0 := fun i => by
    rw [main_conjunction_third_group_holds, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hadj : ∀ t : A, t ∈ Algebra.adjoin k (Set.range u) := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨theta_operator_algebra, surj_witness⟩ := T.existence_of_specialization_graded_lifts_homogeneous hb select_local_pick_structure h_aeval_zero_20
  let Z := T.map alg_hom_to_triv_sq_zero_ext_dual_number_tangent_space theta_operator_algebra - T.map (inlAlgHom k A Ω[A⁄k]) theta_operator_algebra
  have h_z_nonneg : T.map (fstHom k A Ω[A⁄k]) Z = 0 := by
    rw [map_sub, taylor_map_composition T _ _ (AlgHom.id k A) (fun t => by simp [alg_hom_to_triv_sq_zero_ext_apply]),
      taylor_map_composition T _ _ (AlgHom.id k A) (fun t => rfl), sub_self]
  obtain ⟨z, hz⟩ := has_root_lift_surjective_alg_hom T (fstHom k A Ω[A⁄k]) (fun t => ⟨inl t, rfl⟩)
    (fun s hs => triv_sq_zero_ext_nilpotent_of_fst_zero hs) Z ⟨_, by rw [h_z_nonneg]; exact taylor_coefficient_zero_polynomial_base_change T h0 A⟩
  have h_z_fst_eq : ∀ a, (z a).fst = algebraMap k A (e a) := fun a =>
    congrFun (taylor_coefficient_uniqueness_dual_number_tangent_space T (T.divisibility_condition_sigma_equiv _ hz) (by rw [h_z_nonneg]; exact taylor_coefficient_zero_polynomial_base_change T h0 A)) a
  choose c' hc' using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (kahler_diff_in_span_of_adjoin u hadj (z a).snd)
  choose c hc using fun a l => Ideal.Quotient.mk_surjective (c' a l)
  refine ⟨c, fun R _ _ x y P Q hP hQ => ?_⟩
  have existence_of_differentiable_determinant_function : J ≤ RingHom.ker (aeval fun l => inl (x l) + inr (y l) : MvPolynomial (Fin (r + 1)) k →ₐ[k] _) := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨i, rfl⟩)
    · have h1 := (T.valuation_condition_equiv_invariance hP).1
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one] at h1 ⊢
      rw [h1, sub_self]
    · exact (T.valuation_condition_equiv_invariance hP).2 i
  let φ : A →ₐ[k] DualNumber R :=
    Ideal.Quotient.liftₐ J (aeval fun l => inl (x l) + inr (y l)) fun p hp => existence_of_differentiable_determinant_function hp
  have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval (fun l => inl (x l) + inr (y l)) p := fun p => rfl
  have hfst : ∀ p, (aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p).fst = aeval x p := fun p => by
    have h := aeval_commutes_alg_hom (fstHom k R R) (fun l => inl (x l) + inr (y l)) p
    have hx : (fun l => fstHom k R R (inl (x l) + inr (y l))) = x := funext fun l => by simp
    rw [hx] at h
    exact h.symm
  have log_height_comp : T.map φ theta_operator_algebra = P :=
    unique_solution_of_truncated_system T (T.divisibility_condition_sigma_equiv φ surj_witness) hP (funext fun l => by show φ (Ideal.Quotient.mk J (X l)) = _; rw [hφ, aeval_X])
  have sesquilinear_ne_zero : T.map ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) theta_operator_algebra = Q :=
    unique_solution_of_truncated_system T (T.divisibility_condition_sigma_equiv _ surj_witness) hQ (funext fun l => by
      show inl (φ (Ideal.Quotient.mk J (X l))).fst = _; rw [hφ, aeval_X]; simp)
  have hPQ : T.map (alg_hom_to_dual_number φ) Z = P - Q := by
    rw [map_sub, taylor_map_composition T _ _ φ (alg_hom_to_dual_number_comp φ),
      taylor_map_composition T _ _ ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) (fun t => alg_hom_to_dual_number_inl φ t),
      log_height_comp, sesquilinear_ne_zero]
  refine hPQ ▸ taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ hz) (funext fun a => ?_)
  have hza : z a = inl (algebraMap k A (e a)) + inr (∑ l, c' a l • KaehlerDifferential.D k A (u l)) := by
    ext
    · simp [h_z_fst_eq]
    · simp [hc']
  rw [hza]
  ext
  · simp [alg_hom_to_dual_number, AlgHom.commutes, algebraMap_eq_inl']
  · simp only [alg_hom_to_dual_number, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
      snd_inr, zero_add, map_sum, lift_smul_eq, lift_maps_D]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hc a l, hφ, hfst]
    show _ * (φ (Ideal.Quotient.mk J (X l))).snd = _
    rw [hφ, aeval_X]
    simp

end valuation_height_bounds_3.derivation_height_main.addition_law_exists
