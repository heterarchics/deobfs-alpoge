import Proofs.frame_pade_approximation
import Proofs.p_adic_relation_props
import Proofs.padic_lift_structure
import Proofs.adjugate_intertwining

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop)
open Ideal (mem_span_singleton)

section
variable {P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop}
  {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → Prop}
theorem Q_holds_for_large_primes (h : ∀ D C p [Fact p.Prime] (e : p_adic_data_structure D C p), Top.is_zero_or_monomial D → 3 < p → Q e) : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem Q_from_P_via_transfer (h : uniformly_eventually_holds_p_adic_valuation_galois_2 P) (k : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ c, P e c → Q e) : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => Q e := fun D C g s =>
  let ⟨c, _, h⟩ := h D C g s
  let ⟨c', _, k⟩ := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem dot_product_bounded_by_one (s : filtration_structure_module_map_teichmuller_2.approx_condition_A) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem toE {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : universal_property_over_primes P) : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toapprox_condition_A).imp fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A u) l⟩
theorem toP {P : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop} (h : uniform_predicate_for_all_primes P) :
    universal_property_over_primes fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (dot_product_bounded_by_one e.toapprox_condition_A)⟩

variable {p : ℕ}
theorem option_degree_weight (w : loc_global_hypotheses) (e : Loc p) : growth_condition_siegel_parabolic_covering p e.W := by
  obtain ⟨⟨-, h, m⟩, pa, -, -, -, ac, -⟩ := w.2 p e
  have m' : IsLocalRing.maximalIdeal e.W = project_onto_lie_g p e.W :=
    m.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)))
  refine ⟨e.v.hp.1, pa, m' ▸ IsLocalRing.maximalIdeal.isMaximal _, fun f monomial_to_poly d => ?_⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (IsLocalRing.residue _)) (by rw [monomial_to_poly.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, m'] at ha
  exact ⟨a, mem_span_singleton.1 ha⟩
theorem inclusion_map_injective_pade_approximation_main (e : Loc p) : Function.Injective e.ι := fun _ _ h =>
  have := congrArg Subtype.val h
  Subtype.ext (Subtype.ext this)
theorem divisibility_reflects_along_inclusion (e : Loc p) {a b : e.W} (h : e.ι a ∣ e.ι b) : a ∣ b := by
  obtain ⟨w, h⟩ := h
  have h' := congrArg Subtype.val h
  by_cases z : a.1 = 0
  · rw [show a = 0 from Subtype.ext z, map_zero, zero_mul, map_eq_zero_iff _ (inclusion_map_injective_pade_approximation_main e)] at h
    exact h ▸ dvd_zero a
  refine ⟨⟨b.1 / a.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  change ((b.1 / a.1 : e.K) : ℂ) ∈ e.w.V
  rw [Subfield.coe_div, show (b.1 : ℂ) = a.1 * w from h', mul_div_cancel_left₀ _ fun u => z (Subtype.ext u)]
  exact w.2

section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : presentation_data_pade_approximation_main p W m}
theorem krull_intersection_zero (h : p_adic_complete_regular p A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.2.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem isUnit_of_isUnit_mod_p_pow (h : IsAdicComplete (project_onto_lie_g p A) A) {a b : A} (u : IsUnit a) (k : (p : A) ∣ b - a) : IsUnit b := by
  have := u.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (mem_span_singleton.2 k)) u.unit⁻¹.1)
  rwa [mul_add, mul_left_comm, u.mul_val_inv, mul_one, mul_one, sub_add_cancel] at this
theorem is_unit_of_not_dvd_maximal (h : p_adic_complete_regular p A) (m : (project_onto_lie_g p A).IsMaximal) {a : A} (k : ¬ (p : A) ∣ a) : IsUnit a := by
  obtain ⟨b, c, u, e⟩ := m.exists_inv (mt mem_span_singleton.1 k)
  exact isUnit_of_mul_isUnit_right (isUnit_of_isUnit_mod_p_pow h.2 isUnit_one (b := b * a) (by
    rw [← e, sub_add_cancel_left, dvd_neg]; exact mem_span_singleton.1 u))
theorem computable_pred_nat_dvd (f : A →+* B) {a : A} {i : ℕ} (h : (p : A) ^ i ∣ a) : (p : B) ^ i ∣ f a := by simpa using map_dvd f h
theorem map_dvd_2 (f : A →+* B) {a : A} (h : (p : A) ∣ a) : (p : B) ∣ f a := by simpa using map_dvd f h
theorem dvd_lift_of_regular {f : A →+* B} (s : truncation_cone_approximation p f) (r : IsRegular (p : B)) (i : ℕ) : ∀ a, (p : B) ^ i ∣ f a → (p : A) ^ i ∣ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro a ⟨c, h⟩
    obtain ⟨a, rfl⟩ := s a ⟨p ^ i * c, by rw [h]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at h
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (ih a ⟨c, r.1 h⟩)
theorem injective_of_p_regular {f : A →+* B} (s : truncation_cone_approximation p f) (h : p_adic_complete_regular p A) (r : IsRegular (p : B)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun a z => krull_intersection_zero h fun i => dvd_lift_of_regular s r i a (z ▸ dvd_zero _)
theorem p_regular_of_maximal (m : (project_onto_lie_g p A).IsMaximal) (n : project_onto_lie_g p B ≠ ⊤) (f : A →+* B) : truncation_cone_approximation p f := fun _ h => mem_span_singleton.1
  ((m.eq_of_le (Ideal.comap_ne_top f n) (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one f)).ge (mem_span_singleton.2 h))
theorem induces_etale_map_mod_p.comp {η : R →+* S} {θ : S →+* A} : induces_etale_map_mod_p p η → induces_etale_map_mod_p p θ → induces_etale_map_mod_p p (θ.comp η) := fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a c, by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, d, RingHom.comp_assoc]⟩
theorem identity_is_lift : induces_etale_map_mod_p p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem compatible_lift_data.comp {φ ψ χ} {i : R →+* S} {k : S →+* A} (a : compatible_lift_data p φ ψ i) (b : compatible_lift_data p ψ χ k) : compatible_lift_data p φ χ (k.comp i) :=
  ⟨b.1, b.2.1, b.2.2.1, by rw [← RingHom.comp_assoc, b.2.2.2.1, RingHom.comp_assoc, a.2.2.2.1, RingHom.comp_assoc],
    a.2.2.2.2.comp b.2.2.2.2⟩
theorem compatible_lift_data.self {φ ψ} {i : R →+* S} (a : compatible_lift_data p φ ψ i) : compatible_lift_data p ψ ψ (RingHom.id S) := ⟨a.1, a.2.1, a.2.2.1, rfl, identity_is_lift⟩
theorem compatible_lift_data.theta_image_set {φ ψ} {i : R →+* S} (o : compatible_lift_data p φ φ (RingHom.id R)) (a : compatible_lift_data p φ ψ i) : truncation_cone_approximation p i := p_regular_of_maximal o.2.1 a.2.1.ne_top i
abbrev presentation_data_pade_approximation_main.up (U : presentation_data_pade_approximation_main p W m) (i : U.S →+* B) (h : p_adic_complete_regular p B) (k : induces_etale_map_mod_p p i) : presentation_data_pade_approximation_main p W m :=
  ⟨B, i.comp U.j, fun l => i (U.t l), h, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ U.etale_and_subring.comp k⟩
theorem parabolic_automorphism_structure.identity_is_polynomial_growth : parabolic_automorphism_structure U U (RingHom.id _) := ⟨rfl, fun _ => rfl⟩
theorem parabolic_automorphism_structure.comp {π π'} (a : parabolic_automorphism_structure U V π) (b : parabolic_automorphism_structure V T π') : parabolic_automorphism_structure U T (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => (congrArg π' (a.2 i)).trans (b.2 i)⟩
theorem parabolic_automorphism_structure.pair_element {π} (a : parabolic_automorphism_structure U V π) (z : V.S →+* A) : (z.comp π).comp U.j = z.comp V.j := by rw [RingHom.comp_assoc, a.1]
theorem presentation_data_pade_approximation_main.is_clearable_by_scaling.mono {𝒪 𝒪'} (h : U.is_clearable_by_scaling 𝒪) (k : ∀ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 → z ∈ 𝒪') : U.is_clearable_by_scaling 𝒪' :=
  fun f u => h f fun z s o => u z s (k z s o)
variable (w : growth_condition_siegel_parabolic_covering p W)
include w
theorem inverse_shift_cancels (shift_odd_indexed_linear_map : p_henselian_extension_completeness) {𝒪} (h : U.is_clearable_by_scaling 𝒪) {f g : U.S} (k : ∀ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 → z f = z g) : f = g :=
  sub_eq_zero.1 (krull_intersection_zero U.pad fun l => (shift_odd_indexed_linear_map p W m U w).1 𝒪 h l _ fun z s o => by rw [map_sub, k z s o, sub_self]; exact dvd_zero _)
theorem matrix_equality_on_adic_open (shift_odd_indexed_linear_map : p_henselian_extension_completeness) {𝒪} (h : U.is_clearable_by_scaling 𝒪) {a b : Type} {f g : Matrix a b U.S} (k : ∀ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 → f.map z = g.map z) : f = g :=
  Matrix.ext fun i j => inverse_shift_cancels w shift_odd_indexed_linear_map h fun z s o => congrFun₂ (k z s o) i j
theorem prod_card_bound (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_dual_basis) {π π'} (a : parabolic_automorphism_structure U V π) (b : parabolic_automorphism_structure U V' π') : ∃ (T : presentation_data_pade_approximation_main p W m) (ρ : _) (ρ' : _), parabolic_automorphism_structure V T ρ ∧ parabolic_automorphism_structure V' T ρ' ∧
    ρ'.comp π' = ρ.comp π ∧ ∀ (A : Type) [CommRing A] (u : V.S →+* A) (v : V'.S →+* A), IsAdicComplete (project_onto_lie_g p A) A →
      v.comp π' = u.comp π → ∃ z : T.S →+* A, z.comp ρ = u ∧ z.comp ρ' = v := by
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := quarter_min p _ _ V.S π' w.1 V'.pad ((twisted_eval_hom p W m U w).1 _ _ b) π V.pad.1
  exact ⟨V.up i h1 h2, i, y, ⟨rfl, fun _ => rfl⟩, ⟨(b.pair_element y).symm.trans ((congrArg (RingHom.comp · U.j) h3).trans (a.pair_element i)), fun l =>
    (congrArg y (b.2 l)).symm.trans ((DFunLike.congr_fun h3 _).trans (congrArg i (a.2 l)))⟩, h3, fun A _ u v c e => (h4 A u v c e).exists⟩
theorem swap_sum_components (twisted_eval_hom : p_henselian_ring_conditions) (c : IsAdicComplete (project_onto_lie_g p A) A) (q : (project_onto_lie_g p A).IsPrime) (z : U.S →+* A) :
    ∃ (V : presentation_data_pade_approximation_main p W m) (π : _) (z' : V.S →+* A), parabolic_automorphism_structure U V π ∧ V.data_structure_height_bounds_and_theta_series_approximation ∧ z'.comp π = z := by
  obtain ⟨-, -, -, -, lo, n, ε, o, pr⟩ := twisted_eval_hom p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ project_onto_lie_g p A := not_forall.1 fun h => q.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := lo (ε i)
  obtain ⟨z', e, -⟩ := h5 A z c (isUnit_of_isUnit_mod_p_pow c isUnit_one (mem_span_singleton.1 ((q.mem_or_mem (by
    rw [mul_sub, ← map_mul, (o.idem i).eq, mul_one, sub_self]; exact zero_mem _)).resolve_left hi)))
  have e1 : π (ε i) = 1 := h2.mul_left_cancel (by rw [← map_mul, (o.idem i).eq, mul_one])
  have l : Ideal.span {(p : U.S), 1 - ε i} ≤ (project_onto_lie_g p V.S).comap π := Ideal.span_le.2 (by
    rintro _ (rfl | rfl) <;> simp [e1, Ideal.mem_span_singleton_self])
  simp only [e1, one_pow, one_mul, ← mem_span_singleton] at h3 h4
  refine ⟨V, π, z', h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (map_one z' ▸ almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one z' ((Ideal.eq_top_iff_one _).1 t))),
    fun {a b} h => ?_⟩, e⟩
  obtain ⟨a', -, ha⟩ := h3 a
  obtain ⟨b', -, hb⟩ := h3 b
  obtain ⟨k, hk⟩ := h4 (a' * b') (by
    convert sub_mem (sub_mem h (Ideal.mul_mem_right b _ ha)) (Ideal.mul_mem_left _ (π a') hb) using 1
    rw [map_mul]; ring)
  have s : ∀ {A : Type} [CommRing A] {I : Ideal A} {a b : A}, a - b ∈ I → b ∈ I → a ∈ I := fun h k => (Submodule.sub_mem_iff_left _ k).1 h
  exact ((pr i).mem_or_mem (((pr i).mem_or_mem (Ideal.span_mono (by simp) hk)).resolve_left fun u => (pr i).ne_top
    ((Ideal.eq_top_iff_one _).2 (s (Ideal.subset_span (Or.inr rfl)) ((pr i).mem_of_pow_mem _ u))))).imp
    (fun u => s ha (l u)) fun u => s hb (l u)
end

section
variable {n l m m' : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {g g' G G' G'' : sq_matrix n A} {φ : A →+* A}
theorem property_z_monotone_in_R (h : is_good_transform H.L g) : weight_condition_and_lattice_diff H ⊤ g := ⟨h, fun _ _ _ => AddSubgroup.mem_top _⟩
theorem is_unit_det_of_is_unit (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem hasse_deriv_transport_ring_hom {x : R →+* A} {ψ} {z : A →+* B} (h : is_eisenstein_conjugate p H a φ x G) (e : z.comp φ = ψ.comp z) : is_eisenstein_conjugate p H a ψ (z.comp x) (G.map z) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := almost_complex_lattice_automorphic.weight_decomposition_data.lift_ideal_map z (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one z) t
  rw [← RingHom.comp_assoc x φ, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem relation_map_ring_homomorphism {ψ} {z : A →+* B} (h : commutes_with_all_tovs φ G G' g) (e : z.comp φ = ψ.comp z) : commutes_with_all_tovs ψ (G.map z) (G'.map z) (g.map z) := by
  rw [commutes_with_all_tovs, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, e, RingHom.coe_comp]
theorem isometry_composition (h : commutes_with_all_tovs φ G G' g) (k : commutes_with_all_tovs φ G' G'' g') : commutes_with_all_tovs φ G G'' (g' * g) := by
  rw [commutes_with_all_tovs, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem isometry_inverse (u : IsUnit g) (h : commutes_with_all_tovs φ G G' g) : commutes_with_all_tovs φ G' G g⁻¹ := by
  rw [commutes_with_all_tovs, ← mul_nonsing_inv_cancel_right g G' (is_unit_det_of_is_unit u), h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (is_unit_det_of_is_unit u),
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem hensel_lift_symmetry {d x y} (u : IsUnit g) (h : derivation_compatibility_condition_p_adic_valuation_galois_2 H a b d x y g) : derivation_compatibility_condition_p_adic_valuation_galois_2 H b a d y x g⁻¹ := by
  have e := almost_complex_lattice_automorphic.weight_decomposition_data.differential_matrix_data.derivation_matrix_product_levi d g⁻¹ g
  have i := nonsing_inv_mul _ (is_unit_det_of_is_unit u)
  have j := mul_nonsing_inv _ (is_unit_det_of_is_unit u)
  rw [i, show (1 : sq_matrix n A).map d = 0 from Matrix.ext fun i j => by simp [one_apply, apply_ite d]] at e
  unfold derivation_compatibility_condition_p_adic_valuation_galois_2 at h ⊢
  generalize ad H.L A _ = s at h ⊢
  generalize ad H.L A _ = t at h ⊢
  linear_combination (norm := noncomm_ring) i * s * g⁻¹ - e * g⁻¹ - g⁻¹ * h * g⁻¹ - (g⁻¹.map d + g⁻¹ * t) * j
theorem diagonal_satisfies_relation (d : Fin n → A) : strict_weight_vanishing H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem relation_transfer_via_unit (u : IsUnit g) (f : strict_weight_vanishing H μ g) (f' : strict_weight_vanishing H μ G') (h : commutes_with_all_tovs φ G G' g) : strict_weight_vanishing H μ G := by
  rw [← nonsing_inv_mul_cancel_right g G (is_unit_det_of_is_unit u), isometry_inverse u h]
  exact relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation (quotient_ker_map_first (product_inverse_in_S f (is_unit_det_of_is_unit u)) φ) f') f
theorem torsion_element_is_diagonal {S : Subring A} (h : g ∈ algebraic_group_decomposition.T H S) : ∃ d, g = diagonal d := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨ν, u, -, -, rfl⟩ := h; exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨d, rfl⟩ := a; obtain ⟨d', rfl⟩ := b; exact ⟨_, diagonal_mul_diagonal d d'⟩
theorem map_ring_homomorphism (f : A →+* B) (N : ℕ) (ν) : (diagonal_twist p H μ N ν A).map f = diagonal_twist p H μ N ν B := by
  rw [diagonal_twist, diagonal_map (map_zero f)]; simp [diagonal_twist]
theorem map_commutes_with_special_element (f : A →+* B) : restricted_submatrix_determinant H μ (G.map f) = f (restricted_submatrix_determinant H μ G) := (f.map_det _).symm
theorem unit_under_regular_and_weight_conditions (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) (h : index_type_third_coproduct p H μ ⊤ G) (f : strict_weight_vanishing H μ G) : IsUnit (restricted_submatrix_determinant H μ G) := by
  obtain ⟨g, a, rfl⟩ := h
  have f' := product_inverse_in_S (fun i j l => (r.pow _).1 (((diagonal_mul _ g i j).symm.trans (f i j l)).trans (mul_zero _).symm)) (bounded_det_F a)
  refine isUnit_det_of_right_inverse (B := g⁻¹.submatrix Subtype.val Subtype.val) (Matrix.ext fun i j => ?_)
  rw [← submatrix_one _ Subtype.val_injective, ← mul_nonsing_inv g (bounded_det_F a), submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1), Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by
      rw [f' k j (j.2.symm ▸ (abs_le.1 (w k)).2.lt_of_ne k.2), mul_zero], add_zero]
  simp [weight_condition_commute_frobenius, i.2]
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {α β : sq_matrix D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : partition_data e L} {b : partition_data e L'} {κ : sq_matrix D.n (contraction_like_map p)} {y : vec_2 D.n ℝ}
theorem transform_mul_action {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : matrix_to_complex e (g * h) = matrix_to_complex e g * matrix_to_complex e h :=
  Matrix.map_mul (f := e.w.V.subtype.comp e.ι)
theorem valuation_commutes_with_ring_hom (z : A →+* B) (j x x' Γ f) : z (val e a a' j x x' Γ f) = val e a a' (z.comp j) (z.comp x) (z.comp x') (Γ.map z) f :=
  (MvPolynomial.hom_eval₂ f j z _).trans (congrArg (f.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl)))
theorem fixed_point_eigenvalue_one (h : ∀ x ∈ e.𝔱, α *ᵥ x = x) : transpose_2 α D.y₀ = D.y₀ := (Submodule.span_le (p := LinearMap.eqLocus
    (α.map (Rat.cast : ℚ → ℝ)).mulVecLin LinearMap.id)).2 (by
  rintro _ ⟨x, u, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm.trans (congrArg _ (congrFun (h x u) i))) e.tower_one_lower_bound.1.2.2
theorem annihilator_preserved_under_exponential (h : multiplier_structure D D d α) {x : vec_2 D.n ℂ} (c : ∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) : ∀ y ∈ D.X, D.embed_right_real y *ᵥ le_pow_base_bound α *ᵥ x = 0 := fun y u => by
  have i := c _ ((inv_integral_extension_automorphism h).2.1.2 y u)
  have k : ∀ z, le_pow_base_bound α * ad D.L ℂ z = ad D.L ℂ (le_pow_base_bound α *ᵥ z) * le_pow_base_bound α := B.ad_intertwining_map (Rat.castHom ℂ) h.2.1.1
  have t : le_pow_base_bound α⁻¹ *ᵥ unit_conjugate y = unit_conjugate (transpose_2 α⁻¹ y) := funext fun i => by simp [le_pow_base_bound, transpose_2, unit_conjugate, mulVec, dotProduct]
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← one_mulVec (unit_conjugate y), ← unit_mul_inv_eq_one_sieve_and_relation_foundation h, ← mulVec_mulVec, mulVec_mulVec x, ← k, ← mulVec_mulVec, t]
  exact (congrArg _ i).trans (mulVec_zero _)
theorem product_preserves_pade_approximation_main (h : multiplier_structure D D d β) (u : renaming_disjoint_prop e.w D α) (v : renaming_disjoint_prop e.w D β) : renaming_disjoint_prop e.w D (α * β) := fun x c => by
  rw [mul_integral_extension_automorphism_4, ← mulVec_mulVec]
  exact (v x c).trans (u _ (annihilator_preserved_under_exponential h c))
theorem implies_pade_approximation_main (h : matroid_structure_entropy_decomposition_determinant_4 D p β) : renaming_disjoint_prop e.w D β := by
  obtain ⟨d, c, h⟩ := h
  have k : ∀ β, multiplier_structure D D d β → ∀ x : vec_2 D.n ℂ, (∀ i, x i ∈ e.w.V) → ∀ i, (le_pow_base_bound β *ᵥ x) i ∈ e.w.V := fun β h x u i =>
    show ∑ j, le_pow_base_bound β i j * x j ∈ e.w.V from sum_mem fun j _ => mul_mem (by
      obtain ⟨Z, z⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
      obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom e.w.V)
      obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
        e.w.lt.ne (by simpa using (e.w.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
      have q' : (w : ℂ) * d = 1 := by simpa using congrArg e.w.V.subtype q
      have z' : (Z i j : ℂ) = d * β i j := by exact_mod_cast (congrFun₂ z i j : (Z i j : ℚ) = d * β i j)
      rw [show le_pow_base_bound β i j = w * Z i j by rw [z', ← mul_assoc, q', one_mul]; rfl]
      exact mul_mem w.2 (intCast_mem _ _)) (u j)
  exact fun x _ => ⟨k β h x, fun u => by simpa only [mulVec_mulVec, norm_of_unit_mul_inv_eq_one h, one_mulVec] using k _ (inv_integral_extension_automorphism h) _ u⟩
theorem power_preserves_relation (h : multiplier_structure D D d α) (u : renaming_disjoint_prop e.w D α) (N : ℕ) : multiplier_structure D D (d ^ N) (α ^ N) ∧ renaming_disjoint_prop e.w D (α ^ N) := by
  induction N with
  | zero => exact ⟨positive_d, implies_pade_approximation_main ⟨1, Nat.coprime_one_left p, positive_d⟩⟩
  | succ N ih => rw [pow_succ, pow_succ]; exact ⟨mul_integral_extension_automorphism_3 ih.1 h, product_preserves_pade_approximation_main h ih.2 u⟩
theorem invariance_under_factorization {β' τ h} (k : matrix_degree_bounded.toroidal_decomposition_data e.w e.𝔱 3 h τ) (u : α * β = β' * (τ * e.δ ^ N)) : transpose_2 α (transpose_2 β D.y₀) = transpose_2 β' D.y₀ := by
  rw [← hom_composition_action, u, hom_composition_action, fixed_point_eigenvalue_one (e := e) fun x m => ?_]
  rw [← mulVec_mulVec, show e.δ ^ N *ᵥ x = x from N.rec (one_mulVec x) fun N ih => by
    rw [pow_succ, ← mulVec_mulVec, e.M_of.opaque_composition_claim.2.1 x m, ih], k.2.1 x m]
theorem membership_preserved_under_gamma_action {γ : gl_int D.n} (g : γ ∈ D.tag_of L) : weight_lattice_closure e N α y → weight_lattice_closure e N (int_vec_to_rat γ * α) y := fun ⟨d, β, β', τ, h, a, b, c, r⟩ =>
  ⟨d, β, int_vec_to_rat γ * β', τ, h, a, b, one_mul d ▸ mul_integral_extension_automorphism_3 (unit_for g) c, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, by
    rw [mul_assoc, r.2.2.2.2.2, mul_assoc]⟩
theorem double_coset_image {E₀ M} {a a' : partition_data e (3 * M)} {ξ index_map_2 Γ} (r : triangular_group_structure e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) (o : weight_lattice_closure e N α y)
    (t : principal_element_conditions e N a a' κ α y ξ index_map_2 Γ) : renaming_disjoint_prop e.w D α ∧ ∃ x x' ε ε' ν, ∃ s ∈ fixed_torus_set e, ξ = e.ι.comp x ∧ index_map_2 = e.ι.comp x' ∧
      (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧ Γ = (ε'⁻¹ * (s * diagonal_twist p e.H e.μ N ν e.W * ε)).map e.ι ∧
      (is_good_transform e.H.L ε ∧ strict_weight_vanishing e.H e.μ ε ∧ ∀ G, lift_compatibility_condition e a e.sigma_on_W x G → commutes_with_all_tovs e.sigma_on_W G (weight_condition_commute_frobenius p e.H e.μ e.W) ε) ∧
      is_good_transform e.H.L ε' ∧ strict_weight_vanishing e.H e.μ ε' ∧ ∀ G, lift_compatibility_condition e a' e.sigma_on_W x' G → commutes_with_all_tovs e.sigma_on_W G (weight_condition_commute_frobenius p e.H e.μ e.W) ε' := by
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ := o
  obtain ⟨-, -, E, E', u, u', w⟩ := t
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := r
  obtain ⟨q, ν, s, hs, l, v⟩ := f.ty1 N τ ⟨h, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩
  obtain ⟨x, ε, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := r M c a m β ξ E ⟨d, cd, hb⟩ u
  obtain ⟨x', ε', f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := r M c a' m' β' index_map_2 E' ⟨d, cd, hb'⟩ (invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no ▸ u')
  have k := power_preserves_relation f.del.1 f.del.2 N
  refine ⟨?_, x, x', ε, ε', ν, s, hs, e1, f1, l, Matrix.map_injective e.w.V.subtype_injective (matrix_congruence_left_cancellation u ?_), ⟨e2, g_inverse_lipschitz, bounded_height_and_index_main_implication⟩, f2, l_fixes_vector_c, bracket_c_a_zero⟩
  · rw [← mul_one α, ← right_inv_2 hb, ← mul_assoc, n0_mul_pow_three_le_no]
    exact product_preserves_pade_approximation_main (inv_integral_extension_automorphism hb) (product_preserves_pade_approximation_main (mul_integral_extension_automorphism_3 one_le_two_pow_nat k.1) (implies_pade_approximation_main ⟨d, cd, hb'⟩) (product_preserves_pade_approximation_main k.1 q k.2)) (implies_pade_approximation_main ⟨d, cd, inv_integral_extension_automorphism hb⟩)
  obtain ⟨t, rfl⟩ := torsion_element_is_diagonal ht
  obtain ⟨s, rfl⟩ := torsion_element_is_diagonal hs.1
  have cm : diagonal t * matrix_to_complex e (diagonal s * diagonal_twist p e.H e.μ N ν e.W) = matrix_to_complex e (diagonal s * diagonal_twist p e.H e.μ N ν e.W) * diagonal t := by
    rw [diagonal_twist, diagonal_mul_diagonal, show matrix_to_complex e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : matrix_to_complex e ε'⁻¹ * matrix_to_complex e ε' = 1 := by
    rw [← transform_mul_action, nonsing_inv_mul _ (is_unit_det_of_is_unit f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = matrix_to_complex e _ * E
  rw [← w, ← mul_one α, ← right_inv_2 hb, ← mul_assoc, n0_mul_pow_three_le_no, ← Matrix.one_mul E', ← i, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), bracket_mul_vec_commute_phi, Matrix.mul_assoc _ (matrix_to_complex e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, transform_mul_action _ F, ← Matrix.mul_assoc _ _ (matrix_to_complex e F), cm, Matrix.mul_assoc _ _ (matrix_to_complex e F), ← eventually_property_c_at_top, transform_mul_action ε'⁻¹, transform_mul_action _ ε]
  simp only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hb, Matrix.mul_one]
theorem extension_with_composed_map (h3 : 3 < p) (l : 3 ∣ L) {η g ξ E} (o : Over a b η g α) (h : a.is_pull_family ξ y E) :
    ∃ E', b.is_pull_family (ξ.comp η) (transpose_2 α y) E' ∧ E' * le_pow_base_bound α = (g.1.map ξ).map e.w.V.subtype * E := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 ξ y E h
  rw [unique_idempotent_eigenvalue_bounds h3 l u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem over_structure_implies_unit_and_weight {η g} (o : Over a b η g α) : is_good_transform e.H.L g.1 ∧ strict_weight_vanishing e.H e.μ g.1 :=
  ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun i j h => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]
    omega)⟩
theorem under_ring_homomorphism {η g φ} (k : (e.prod_pow_units a φ).base_change_data p e.H e.μ ⊤) (o : Over a b η g α) (h : p_adic_complete_regular p A) (x : a.R →+* A) :
    filtration_structure_filtration_weight_decomposition a b x (x.comp η) (g.1.map x) := fun _ φ' d =>
  have := h.2
  (almost_complex_lattice_automorphic.weight_decomposition_data.lift_condition_for_members k).flat_map_eq (b := e.prod_pow_units b φ') (Ideal.mem_span_singleton_self _) (fun i => by
    have := o.1 i
    rw [← e.hH.2.1] at this
    simpa [derivation_compatibility_condition_p_adic_valuation_galois_2, p_adic_data_structure.prod_pow_units, a.dt, ite_smul] using this) d

end almost_complex_lattice_automorphic.pade_approximation_main
