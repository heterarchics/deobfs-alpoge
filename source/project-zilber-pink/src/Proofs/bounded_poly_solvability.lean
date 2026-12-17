import Proofs.bounded_monic_evaluation
import Proofs.formally_unramified_jacobian_2
import Proofs.ackermann_valuation_transfer
import Proofs.valuation_maximal_ideal

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.subalgebra_etale_solvability
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.e_base_sequence almost_complex_lattice_automorphic.existence_large_set MvPolynomial Set Function fast_growing_bounds_algebraic.K tower_exp_and_integral_bounds
open Algebra (adjoin subset_adjoin)
open Fintype (card)
open scoped Classical
section
variable {k E κ : Type} [Field k] [CommRing E] [Algebra k E] [Fintype κ] {O : Subring k} {b : ℕ} {z : κ → E}
omit [Fintype κ] in
theorem complement_mul_mu {P : MvPolynomial κ k} (h : ∀ a, P.coeff a ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ u => let ⟨a, _, e⟩ := mem_coeffs_iff.1 u; ⟨⟨_, h a⟩, e.symm⟩
theorem def_dense_subspace_set (p : MvPolynomial κ k → Prop) : ∃ (ν : Type) (_ : Fintype ν) (g : ν → MvPolynomial κ k), card ν ≤ (b + 1) ^ card κ ∧
    (∀ l, analytic_path_structure b (g l) ∧ p (g l)) ∧ Ideal.span {P | analytic_path_structure b P ∧ p P} = Ideal.span (range g) := by
  obtain ⟨t, a, e, i⟩ := exists_linearIndependent k {P | analytic_path_structure b P ∧ p P}
  have s : range (Subtype.val : t → _) ≤ Submodule.span k (range fun m : monic_weighted_homogeneous_structure κ b => monomial (monomial_to_poly m) (1 : k)) := by
    rintro _ ⟨P, rfl⟩
    rw [← truncation_inverse_of_bounded_degree (a P.2).1.1]
    exact Submodule.sum_mem _ fun m _ => by
      simpa [smul_monomial] using Submodule.smul_mem _ (P.1.coeff (monomial_to_poly m)) (Submodule.subset_span (R := k) (mem_range_self
        (f := fun m : monic_weighted_homogeneous_structure κ b => monomial (monomial_to_poly m) (1 : k)) m))
  have := i.finite_of_le_span_finite _ _ s
  have := Fintype.ofFinite t
  refine ⟨t, this, _, ((linearIndependent_le_span_aux' _ i _ s).trans (Fintype.card_range_le _)).trans_eq (by simp), fun l => a l.2, ?_⟩
  rw [Subtype.range_coe]
  exact le_antisymm (Ideal.span_le.2 fun P u => Submodule.span_subset_span k _ t (e.ge (Submodule.subset_span u))) (Ideal.span_mono a)
variable (b O) in
structure base_change_data : Prop where
  al : ∀ c, vanishing_ideal_cone_geometry b c → c ∈ O
  flt : ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : μ → ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
    (∀ i l, analytic_path_structure b (map O.subtype (M i l))) → ∀ (x : ν → MvPolynomial σ k) (c : μ → MvPolynomial σ O),
      (∀ i, ∑ l, map O.subtype (M i l) * x l = map O.subtype (c i)) → ∃ y : ν → _, ∀ i, ∑ l, M i l * y l = c i
variable {ν : Type} [Fintype ν] {g : ν → MvPolynomial κ O} (o : base_change_data O b) (n : card κ ≤ b) (p : ∀ l, analytic_path_structure b (map O.subtype (g l)))
  (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l)))
include e
omit [Fintype κ] [Fintype ν] in
theorem g_at_base (l : ν) : aeval z (g l) = 0 := (aeval_map_subtype_eq_aeval O z _).symm.trans (e.ge (Ideal.subset_span ⟨l, rfl⟩))
include o n p
theorem base_change_data.equiv_extension_pointwise_iff (c : card ν ≤ b) {q : MvPolynomial κ O} (h : aeval z q = 0) : q ∈ Ideal.span (range g) := by
  obtain ⟨x, u⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le ((aeval_map_subtype_eq_aeval O z q).trans h))
  obtain ⟨y, v⟩ := o.flt κ Unit ν (fun _ => g) n c (fun _ => p) x (fun _ => q) fun _ => by simpa only [mul_comm] using u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨y, by simpa only [mul_comm] using v ()⟩
theorem base_change_data.linear_combination_of_evaluations {μ ρ : Type} [Fintype μ] [Fintype ρ] (M : μ → ρ → MvPolynomial κ O) (c : card ρ + card μ * card ν ≤ b) (index_three : 1 ≤ b)
    (q : ∀ i l, analytic_path_structure b (map O.subtype (M i l))) {x : ρ → E} (hx : ∀ l, x l ∈ adjoin k (range z))
    (h : ∀ i, ∑ l, aeval z (M i l) * x l ∈ adjoin O (range z)) :
    ∃ y : ρ → E, (∀ l, y l ∈ adjoin O (range z)) ∧ ∀ i, ∑ l, aeval z (M i l) * y l = ∑ l, aeval z (M i l) * x l := by
  choose x' u using fun l => eta_in_adjoin_extension.1 (hx l)
  choose c' v using fun i => eta_in_adjoin_extension.1 (h i)
  choose w t using fun i => Ideal.mem_span_range_iff_exists_fun.1 (e.le (show map O.subtype (c' i) - ∑ l, map O.subtype (M i l) * x' l ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, aeval_map_subtype_eq_aeval, u, v, sub_self]))
  obtain ⟨y, s⟩ := o.flt κ μ (ρ ⊕ μ × ν) (fun i => Sum.elim (M i) fun j => if i = j.1 then g j.2 else 0) n (by simpa using c)
    (fun i => Sum.rec (q i) fun j => by
      rw [Sum.elim_inr]
      split_ifs
      exacts [p _, by rw [map_zero, ← C_0]; exact constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds index_three)]) (Sum.elim x' fun j => w j.1 j.2) c' fun i => by
      rw [sub_eq_iff_eq_add'.1 (t i).symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ d => by simp [d.symm]) (by simp)]
      simp [mul_comm]
  refine ⟨fun l => aeval z (y (.inl l)), fun l => eta_in_adjoin_extension.2 ⟨_, rfl⟩, fun i => ?_⟩
  rw [← v, ← s, Fintype.sum_sum_type, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.univ (α := μ × ν)) fun j _ => by
    rw [Sum.elim_inr, map_mul]
    split_ifs <;> simp only [g_at_base e, map_zero, zero_mul], add_zero]
  simp only [map_mul, Sum.elim_inl]
end
section
variable {C E κ : Type} [CommRing C] [CommRing E] [Algebra C E] {z : κ → E} {A : Subring E} (h : ∀ f, f ∈ A ↔ f ∈ adjoin C (range z))
def matrix_update_algebra_hom : C →+* A := (algebraMap C E).codRestrict A fun c => (h _).2 (Subalgebra.algebraMap_mem _ c)
def twist_unit (i : κ) : A := ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩
theorem eval2_hom_fst_eq_aeval {σ : Type} (y : σ → A) (q : MvPolynomial σ C) : (eval₂Hom (matrix_update_algebra_hom h) y q).1 = aeval (fun i => (y i).1) q :=
  map_eval₂Hom (matrix_update_algebra_hom h) y A.subtype q
theorem eval_constant_coeff (q : MvPolynomial κ C) : (eval₂Hom (matrix_update_algebra_hom h) (twist_unit h) q).1 = aeval z q := eval2_hom_fst_eq_aeval h _ q
theorem proj_second_component {q : MvPolynomial κ C} : eval₂Hom (matrix_update_algebra_hom h) (twist_unit h) q = 0 ↔ aeval z q = 0 := Subtype.ext_iff.trans (eval_constant_coeff h q ▸ Iff.rfl)
theorem eval2hom_surjective : Surjective (eval₂Hom (matrix_update_algebra_hom h) (twist_unit h)) := fun f => (eta_in_adjoin_extension.1 ((h _).1 f.2)).imp fun q u => Subtype.ext ((eval_constant_coeff h q).trans u)
theorem tower_step_of_pointwise {σ : Type} {S : Subring E} (l : S ≤ A) (α : S →+* C) (u : ∀ c, algebraMap C E (α c) = c) (y : σ → A) :
    eval₂Hom (Subring.inclusion l) y = (eval₂Hom (matrix_update_algebra_hom h) y).comp (map α) :=
  ringHom_ext (fun c => by simpa using Subtype.ext (u c).symm) fun i => by simp
end
theorem inv_sq {k E κ ν P : Type} [Field k] [CommRing E] [IsDomain E] [Algebra k E] [Fintype κ] [Fintype ν] [CommRing P] {O : Subring k}
    [ValuationRing O] {b R d : ℕ} {z : κ → E} {g : ν → MvPolynomial κ O} (o : base_change_data O b) (n : card κ ≤ b) (r2 : 2 ≤ R) (bool_flag_fin4 : nat_poly_bound_growth_bound_predicates^[4] R ≤ b)
    (rb' : R ≤ b) (p : ∀ l, analytic_path_structure R (map O.subtype (g l)))
    (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l))) (c : card ν + d + card κ * card ν ≤ b)
    {A A₀ : Subring E} (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (top : ∀ f, f ∈ A₀ ↔ f ∈ adjoin k (range z)) {I : Fin d → κ}
    (i : AlgebraicIndependent k fun b => z (I b)) {a : A} (h : a ≠ 0) {a₀ : A₀} (idempotent_commutes_with_a : a₀.1 = a.1) {f : P →+* A₀}
    (u₀ : ((algebraMap A₀ (Localization.Away a₀)).comp f).Etale) (eval_shifted : ∀ p, ∃ q, f p = eval₂Hom (matrix_update_algebra_hom top) (twist_unit top ∘ I) q) (L : Type)
    [CommRing L] [Algebra A L] [IsLocalization.Away a L] : ((algebraMap A L).comp (eval₂Hom (matrix_update_algebra_hom cl) (twist_unit cl ∘ I))).Etale := by
  have p' := fun l => mv_poly_height_bound_mono (p l) rb'
  let r : ν ⊕ Fin d → _ := Sum.elim g fun b => X (I b)
  have pr : ∀ l, analytic_path_structure R (map O.subtype (r l)) := Sum.rec p fun b => (map_X O.subtype (I b)).symm ▸ variable_satisfies (by omega) _
  have j₀ : is_special_element_def (matrix_update_algebra_hom top) (twist_unit top) (fun l => map O.subtype (r l)) a₀ := formally_unramified_implies_jacobian_condition (I := I) (eval2hom_surjective top)
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 u₀).1 (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors fun u => h (Subtype.ext (idempotent_commutes_with_a.symm.trans (congrArg Subtype.val u))))) eval_shifted
    (fun q u => Ideal.span_mono (range_subset_iff.2 fun l => by
      exact ⟨⟨.inl l, rfl⟩, (proj_second_component top).2 (e.ge (Ideal.subset_span ⟨l, rfl⟩))⟩) (e.le ((proj_second_component top).1 u))) fun b => ⟨.inr b, map_X _ _⟩
  have j₁ : is_special_element_def (matrix_update_algebra_hom cl) (twist_unit cl) r a := fun j => by
    obtain ⟨N, x, u⟩ := j₀ j
    have v : ∀ i, ∑ l, aeval z (pderiv i (r l)) * (x l).1 = (a ^ N * (Pi.single j 1 : κ → A) i).1 := fun i => by
      have := congrArg Subtype.val (u i)
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, eval_constant_coeff, pderiv_map, aeval_map_subtype_eq_aeval] at this
      refine this.trans ?_
      by_cases t : i = j <;> simp [t, idempotent_commutes_with_a]
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := o.linear_combination_of_evaluations n p' e (fun i l => pderiv i (r l)) (by simpa using c) (by omega) (fun i l => by
      rw [← pderiv_map]
      exact mv_poly_height_bound_mono (arithmetical_definability.derivative_coefficient_valuation_bound (pr l) r2 i) bool_flag_fin4) (fun l => (top _).1 (x l).2) fun i => (v i).symm ▸ (cl _).1 (Subtype.prop _)
    refine ⟨N, fun l => ⟨w l, (cl _).2 (w_of_EE_identity l)⟩, fun i => Subtype.ext (.trans ?_ ((w_of_WEx_identity i).trans (v i)))⟩
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, eval_constant_coeff]
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L nz
  have := p_adic_norm_formula O d
  have u := j₁.div_p_in_V (B := L) (I := I) (eval2hom_surjective cl) (Sum.rec (fun l => .inl ((proj_second_component cl).2 (g_at_base e l))) fun b => .inr ⟨b, rfl⟩)
  have u' := finite_presentation_of_localization (B := L) (I := I) (eval2hom_surjective cl) a ⟨Finset.univ.image g, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact le_antisymm (Ideal.span_le.2 (range_subset_iff.2 fun l => (proj_second_component cl).2 (g_at_base e l))) fun q t => o.equiv_extension_pointwise_iff n p' e (by omega) ((proj_second_component cl).1 t)⟩
  let := ((algebraMap A L).comp (eval₂Hom (matrix_update_algebra_hom cl) (twist_unit cl ∘ I))).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) O) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective L nz).comp fun q q' t => map_injective _ O.subtype_injective (i (((aeval_map_subtype_eq_aeval _ _ q).trans
      ((eval2_hom_fst_eq_aeval cl _ q).symm.trans ((congrArg Subtype.val t).trans (eval2_hom_fst_eq_aeval cl _ q')))).trans (aeval_map_subtype_eq_aeval _ _ q').symm)))
  exact @formally_unramified_implies_etale _ _ _ _ _ _ _ _ _ u' u
variable {F : ℕ → ℕ} {b R : ℕ} {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
theorem integral_at_top (flt : matrix_vector_solution_existence F) (o : growth_param_conditions b) (l : b ≤ F b) : Ab (F b) fun _ V => ∀ L, adjoin_set_from_b b ≤ L → base_change_data (is_O_at_point V L) b := fun p hp t V v L u =>
  ⟨fun c h => have := P.algebraic_element_preserved_forward (algebraMap algebraic_closure_Q_in_C ℂ) h
    ⟨(holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b _ this).2.2.2.2.2.1 p hp (l.trans_lt t) V v, u (IntermediateField.subset_adjoin _ _ this)⟩,
  fun σ μ ν _ _ M n n' q x c e => by
    have d : ∀ y i, (Matrix.of fun i l => map (is_O_at_point V L).subtype (M i l)).mulVec y i = ∑ l, map (is_O_at_point V L).subtype (M i l) * y l :=
      fun _ _ => rfl
    obtain ⟨y, s, w⟩ := flt σ μ ν b (Matrix.of fun i l => map (is_O_at_point V L).subtype (M i l)) o n n' q p hp t V v L u x fun i a => by
      rw [d, e, coeff_map]
      exact ⟨((c i).coeff a).2.1, ((c i).coeff a).2.2⟩
    choose y' s' using fun j => complement_mul_mu (O := is_O_at_point V L) (P := y j) fun a => ⟨(w j a).1, (w j a).2⟩
    exact ⟨y', fun i => map_injective _ (is_O_at_point V L).subtype_injective (by
      simp only [map_sum, map_mul, s']
      rw [← d, s, d, e])⟩⟩
theorem val : ValuationRing (is_O_at_point V K) where
  cond' a c := by
    by_cases u : a.1 = 0
    · exact ⟨0, .inr (Subtype.ext (by simp [u]))⟩
    by_cases v : c.1 = 0
    · exact ⟨0, .inl (Subtype.ext (by simp [v]))⟩
    rcases V.mem_or_inv_mem (c.1 / a.1 : algebraic_closure_Q_in_C) with h | h
    · exact ⟨⟨_, h, K.div_mem c.2.2 a.2.2⟩, .inl (Subtype.ext (mul_div_cancel₀ _ u))⟩
    · exact ⟨⟨(c.1 / a.1)⁻¹, h, K.inv_mem (K.div_mem c.2.2 a.2.2)⟩, .inr (Subtype.ext ((congrArg (c.1 * ·) (inv_div _ _)).trans
        (mul_div_cancel₀ _ v)))⟩
theorem top (f : T.R) : f ∈ m.A ⊤ ⊤ ↔ f ∈ adjoin algebraic_closure_Q_in_C (range m.z) := (vanishing_set_closure _ f).trans ⟨adjoin_le_of_subset, fun u => (eta_in_adjoin_extension.1 u).elim fun P e =>
  (complement_mul_mu (O := is_O_at_point ⊤ ⊤) (P := P) fun _ => ⟨trivial, trivial⟩).elim fun Q t => eta_in_adjoin_extension.2 ⟨Q, by rw [← aeval_map_subtype_eq_aeval, t, e]⟩⟩
def property_z_monotone_in_R (T : structure_equiv_lift) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : T.ring_hom_agreement_on_vanishing_elements V K ≃+* is_O_at_point V K :=
  ((is_O_at_point V K).equivMapOfInjective _ (algebraMap algebraic_closure_Q_in_C T.R).injective).symm
theorem algebraMap_id (c : T.ring_hom_agreement_on_vanishing_elements V K) : algebraMap algebraic_closure_Q_in_C T.R (property_z_monotone_in_R T V K c) = c := congrArg Subtype.val ((property_z_monotone_in_R T V K).symm_apply_apply c)
theorem etale_and_subring {ν : Type} [Fintype ν] {g : ν → MvPolynomial m.κ (is_O_at_point V K)} (o : base_change_data (is_O_at_point V K) b) (n : card m.κ ≤ b) (r2 : 2 ≤ R)
    (bool_flag_fin4 : nat_poly_bound_growth_bound_predicates^[4] R ≤ b) (rb' : R ≤ b) (p : ∀ l, analytic_path_structure R (map (is_O_at_point V K).subtype (g l)))
    (e : RingHom.ker (aeval m.z : _ →ₐ[algebraic_closure_Q_in_C] T.R) = Ideal.span (range fun l => map (is_O_at_point V K).subtype (g l)))
    (c : card ν + (T.n + 1) + card m.κ * card ν ≤ b) {f : T.R} (hf : f ∈ adjoin algebraic_closure_Q_in_C (range m.z)) (I) (a : m.A V K) (l : T.ring_hom_agreement_on_vanishing_elements V K ≤ m.A V K)
    (y : Fin (T.n + 1) → m.A V K) (idempotent_commutes_with_a : a.1 = f * (m.z (I 0) * m.J I)) (eval_mv_poly_map : ∀ b, (y b).1 = m.z (I b)) (L : Type) [CommRing L]
    [Algebra (m.A V K) L] [IsLocalization.Away a L] : ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : a = 0
  · have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans h⟩
    exact triv _
  have cl : ∀ f, f ∈ m.A V K ↔ f ∈ adjoin (is_O_at_point V K) (range m.z) := vanishing_set_closure _
  obtain rfl : y = twist_unit cl ∘ I := funext fun b => Subtype.ext (eval_mv_poly_map b)
  have l₀ : T.ring_hom_agreement_on_vanishing_elements ⊤ ⊤ ≤ m.A ⊤ ⊤ := fun _ u => Subring.subset_closure (.inl u)
  obtain ⟨K₀, -, k, -⟩ := eventual_property_implies_finite_dim_extension (eventually_etale_localization m I hf)
  obtain ⟨D, d1, d2, -⟩ := p_adic_lift_bound m I (right_ne_zero_of_mul fun u => h (Subtype.ext (idempotent_commutes_with_a.trans u)))
  have i : AlgebraicIndependent algebraic_closure_Q_in_C fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom algebraic_closure_Q_in_C T.R T.Ω)
    (alg_indep_from_vanishing D (fun b => (d1 b).integrable_zero_2) fun b => (d1 b).map_submodule_by_linear (derivation_kills_algebra_map (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have := val (V := V) (K := K)
  have u := k ⊤ le_top ⊤ ⊤ rfl ⟨a.1, (top _).2 (adjoin_le_of_subset ((cl _).1 a.2))⟩ l₀ (twist_unit top ∘ I) idempotent_commutes_with_a (fun _ => rfl) 
    (Localization.Away (⟨a.1, (top _).2 (adjoin_le_of_subset ((cl _).1 a.2))⟩ : m.A ⊤ ⊤))
  rw [tower_step_of_pointwise cl l (property_z_monotone_in_R T V K).toRingHom algebraMap_id, ← RingHom.comp_assoc]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (mapEquiv _ (property_z_monotone_in_R T V K)).bijective) (inv_sq o n r2 bool_flag_fin4 rb' p e c cl top i h rfl u
    (fun q => ⟨_, DFunLike.congr_fun (tower_step_of_pointwise top l₀ ((is_O_at_point ⊤ ⊤).subtype.comp (property_z_monotone_in_R T ⊤ ⊤).toRingHom) algebraMap_id _) q⟩) L)
theorem lift_preserves_property_probabilistic_independence_bounds (G : fast_growing_structure F) (partial_in_weierstrass : h_prime_avoidance_finite_basis F) (flt : matrix_vector_solution_existence F) (h : bounded_integral_matrix m R) : Ab (F^[3] R) fun _ V => ∀ K, adjoin_set_from_b (F^[2] R) ≤ K →
    (∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.ring_hom_agreement_on_vanishing_elements V K' ≤ m.A V K'), a.1 = m.monomial_two_var c →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth) ∧
    ((∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.monomial_two_var c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) ∧
    ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.ring_hom_agreement_on_vanishing_elements V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
      a.1 = m.monomial_two_var c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale := fun p hp t V v => by
  have l1 : ∀ x, A 1 x ≤ F x := fun x => (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (G.le x)
  have p_adic_prime_nonzero : ∀ x, x ≤ F x := fun x => (lt_ack_right 6 x).le.trans (l1 x)
  obtain ⟨⟨o, n, -, n', -⟩, left_kernel_of_one_minus_eps⟩ := id h
  have o₁ : growth_param_conditions (F R) := o.trans (p_adic_prime_nonzero R)
  have r2 : 2 ≤ F R := le_trans (by norm_num) o₁
  replace n := n.trans (p_adic_prime_nonzero R)
  obtain ⟨ν, _, g, c, q, e⟩ := def_dense_subspace_set (b := F R) fun P : MvPolynomial m.κ algebraic_closure_Q_in_C => aeval m.z P = 0
  rw [← (partial_in_weierstrass T m R h.1).1] at e
  have : sc_reaches_class (iterated_ack_right_bound o₁) (card m.κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound o₁) T.n 0 := ⟨n'.trans (p_adic_prime_nonzero R)⟩
  have : sc_reaches_class (iterated_ack_right_bound o₁) (card ν) 2 := ⟨c.trans (count_in_set (iterated_ack_right_bound o₁) _ _)⟩
  have c1 := (ackermann_bound_index_leq_A1 o₁ (card ν + (T.n + 1) + card m.κ * card ν)).trans (l1 _)
  have c2 := (ackermann_bound_index_leq_A1 o₁ (card (Fin (T.n + 1) → m.κ) + card Unit * card ν)).trans (l1 _)
  choose J delta_x_expansion_sum delta_eq_difference using left_kernel_of_one_minus_eps
  have H := fun K (u : adjoin_set_from_b (F (F R)) ≤ K) => integral_at_top flt (o₁.trans (p_adic_prime_nonzero _)) (p_adic_prime_nonzero _) p hp t V v K u
  choose g' e' using fun K u l => complement_mul_mu fun a => (H K u).al _ (denominator_monotone ((q l).1.2 a) (p_adic_prime_nonzero _))
  choose J' e'' using fun K u I => complement_mul_mu fun a => (H K u).al _ (denominator_monotone ((delta_x_expansion_sum I).2 a) ((p_adic_prime_nonzero _).trans (p_adic_prime_nonzero _)))
  have E := fun K u c => etale_and_subring (H K u) (n.trans (p_adic_prime_nonzero _)) r2 ((iterated_map_bound_bounded_k o₁).trans (l1 _)) (p_adic_prime_nonzero _) (fun l => (e' K u l).symm ▸ (q l).1)
    ((funext (e' K u)).symm ▸ e) c1 (eta_in_adjoin_extension.2 ⟨_, eval_monomial_eq m c⟩)
  have h_main_implication : ∀ K u I, aeval m.z (J' K u I) = m.J I := fun K u I => by rw [← aeval_map_subtype_eq_aeval, e'', delta_eq_difference]
  have g1 : ∀ K, adjoin_set_from_b (F (F R)) ≤ K → ∀ I, m.J I ∈ m.A V K := fun K u I => (vanishing_set_closure _ _).2 (eta_in_adjoin_extension.2 ⟨_, h_main_implication K u I⟩)
  have g2 : ∀ K, adjoin_set_from_b (F (F R)) ≤ K → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.monomial_two_var c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K u c w => by
    obtain ⟨N, a, a1, a2⟩ := integral_dependence_via_adjoin m (z_mul_J_mem_adjoin m) (one_mem _) (fun x z => (m.derivative_injectivity x).elim fun I v => (v.1 (z I)).elim) w
    have s : ∑ I : Fin (T.n + 1) → m.κ, aeval m.z (X (I 0) * J' K u I) * a I = m.monomial_two_var c ^ N := by simp only [map_mul, aeval_X, h_main_implication, mul_comm _ (a _), ← a2, mul_one]
    obtain ⟨y, one_le_y_x, y2⟩ := (H K u).linear_combination_of_evaluations (n.trans (p_adic_prime_nonzero _)) (fun l => (e' K u l).symm ▸ mv_poly_height_bound_mono (q l).1 (p_adic_prime_nonzero _)) ((funext (e' K u)).symm ▸ e)
      (fun (_ : Unit) (I : Fin (T.n + 1) → m.κ) => X (I 0) * J' K u I) c2 (one_le_two.trans (r2.trans (p_adic_prime_nonzero _))) (fun _ I => by
        rw [map_mul, map_X, e'']
        exact mv_poly_height_bound_mono (mv_poly_height_bound_mul n (variable_satisfies (by omega) _) (mv_poly_height_bound_mono (delta_x_expansion_sum I) (p_adic_prime_nonzero R)) r2) ((iterated_map_bound_bounded_k o₁).trans (l1 _))) a1 fun _ => by
      rw [s]
      exact pow_mem (eta_in_adjoin_extension.2 ⟨monomial c 1, by simp [aeval_monomial, main_structure_graded_algebra_evaluation_complex.monomial_two_var]⟩) N
    exact ⟨N, fun I => ⟨_, (vanishing_set_closure _ _).2 (one_le_y_x I)⟩, by simpa only [map_mul, aeval_X, h_main_implication, mul_comm _ (y _)] using ((y2 ()).trans s).symm⟩
  exact fun K u => ⟨fun K' l c w => root_map_cont_diff m (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' (u.trans l) I))
    (g2 K' (u.trans l) c w) (E K' (u.trans l) c), ⟨g1 K u, g2 K u⟩, fun K' l c _ I a l' y s s' => E K' (u.trans l) c I a l' y s s' _⟩

end fast_growing_bounds_algebraic.M.subalgebra_etale_solvability
