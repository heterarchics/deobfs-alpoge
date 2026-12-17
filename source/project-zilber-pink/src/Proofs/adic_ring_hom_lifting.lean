import Proofs.etale_lifting_quotient
import Proofs.unit_separated_ring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.adic_lifting_conditions
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition is_symplectic_form
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : presentation_data_pade_approximation_main p W m}
  {β : A →+* B}

theorem transfer_prop_b (s : truncation_cone_approximation p β) (q : (project_onto_lie_g p B).IsPrime) : (project_onto_lie_g p A).IsPrime :=
  (le_antisymm (fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one β) : (project_onto_lie_g p B).comap β = project_onto_lie_g p A) ▸ q.comap β
theorem lifting_ring_hom_adic_complete (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) {η : R →+* S} (k : p_adic_complete_regular p S) (etale_and_subring : induces_etale_map_mod_p p η) (s : truncation_cone_approximation p β) (a : IsAdicComplete (project_onto_lie_g p A) A)
    (b : IsAdicComplete (project_onto_lie_g p B) B) {x : R →+* A} {F : S →+* B} (e : F.comp η = β.comp x)
    (h : ∀ v, ∃ u, mk (project_onto_lie_g p B) (F v) = mk _ (β u)) : ∃ f : S →+* A, f.comp η = x ∧ β.comp f = F := by
  obtain ⟨g, hg⟩ := bounded_factorial_instance s ((mk _).comp F) h
  have i : Function.Injective (mod_p_map (p := p) β) :=
    Ideal.quotientMap_injective' fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))
  obtain ⟨f, ⟨rfl, f2⟩, -⟩ := el p R S A η hp k etale_and_subring _ a (mem_span_singleton_self _) x g
    (RingHom.ext fun r => i ((DFunLike.congr_fun hg _).trans (congrArg (mk _) (DFunLike.congr_fun e r))))
  exact ⟨f, f2, (el p R S B η hp k etale_and_subring _ b (mem_span_singleton_self _) (β.comp x) ((mk _).comp F) (congrArg (mk _).comp e)).unique
    ⟨RingHom.ext (DFunLike.congr_fun hg), congrArg β.comp f2⟩ ⟨rfl, e⟩⟩
theorem of_commute_condition {τ π l} (a : parabolic_automorphism_structure U T τ) (b : parabolic_automorphism_structure U V π) (e : RingHom.comp l τ = π) : parabolic_automorphism_structure T V l :=
  ⟨(a.pair_element l).symm.trans (e ▸ b.1), fun i => by rw [← a.2, ← b.2, ← e]; rfl⟩
theorem nat_plus_one_le_pow_of_two_le {π : U.S →+* V.S} {z s u} (k : u ∈ s) : product_dimension_structure π z s → product_dimension_structure π z {u} := fun ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, h⟩ =>
  ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, fun _ e => e ▸ h u k⟩
theorem unit_sum_mod_p {n : ℕ} {x x' : R →+* A} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1) (d : ∀ r, (p : A) ∣ x r - x' r) :
    (p : A) ∣ ∑ l, x (u l) * x' (u' l) - 1 := by
  convert dvd_sub (map_dvd_2 x h) (Finset.dvd_sum (s := Finset.univ) fun l _ => (d (u' l)).mul_left (x (u l))) using 1
  simp only [map_sub, map_sum, map_mul, map_one, mul_sub, Finset.sum_sub_distrib]
  ring
theorem block_to_move_alt (w : growth_condition_siegel_parabolic_covering p W) (el : formal_etale_algebraic_uniqueness) (ex : etale_mod_p_lifting) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) {π} (a : parabolic_automorphism_structure U V π) (d : U.data_structure_height_bounds_and_theta_series_approximation) (y : R →+* V.S)
    {ι : Type} [Fintype ι] (c : ι → R) {C : Subring (R ⧸ project_onto_lie_g p R)} (etale_and_subring : C.subtype.Etale)
    (le : C ≤ .closure (Set.range fun i => mk _ (c i))) (s : truncation_cone_approximation p β) (action_preserves_C : IsAdicComplete (project_onto_lie_g p A) A)
    (tuple_x : IsAdicComplete (project_onto_lie_g p B) B) [Nontrivial B] (q : (project_onto_lie_g p A).IsPrime) {f : U.S →+* A} {F : V.S →+* B} (e : F.comp π = β.comp f)
    (h : ∀ r, ∃ u, (p : B) ∣ F (y r) - β u) (k : ∀ i, ∃ t r, IsUnit (f t) ∧ (p : V.S) ∣ π t * y (c i) - π r) :
    ∃ (U' V' : presentation_data_pade_approximation_main p W m) (τ : U.S →+* U'.S) (ρ : V.S →+* V'.S) (ω : U'.S →+* V'.S) (f' : U'.S →+* A), parabolic_automorphism_structure U U' τ ∧ parabolic_automorphism_structure V V' ρ ∧
      parabolic_automorphism_structure U' V' ω ∧ U'.data_structure_height_bounds_and_theta_series_approximation ∧ Nontrivial V'.S ∧ ρ.comp π = ω.comp τ ∧ f'.comp τ = f ∧ ∀ r, ∃ v, (p : V'.S) ∣ ρ (y r) - ω v := by
  choose t r t1 t2 using k
  have unit_l_adic_element : IsUnit (f (∏ i, t i)) := by rw [map_prod]; exact IsUnit.prod_univ_iff.2 t1
  obtain ⟨U₁, π₁, a1, d1, u1, x1⟩ := unit_avoidance_subset w e1 (∏ i, t i) d (fun n => q.ne_top (Ideal.eq_top_of_isUnit_mem _ (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one f n) unit_l_adic_element))
    (mem_span_singleton_self _) fun _ n => (mem_span_singleton.1 n).mul_left _
  obtain ⟨f₁, rfl⟩ := x1 A f action_preserves_C unit_l_adic_element
  obtain ⟨V₁, ρ₁, ω₁, bound_iterated, k_leq_R_bound, card_le_two_pow_T, c0_prime_bound⟩ := prod_card_bound w quarter_min g_inverse_lipschitz a a1
  obtain ⟨F₁, rfl, c1⟩ := c0_prime_bound B F (β.comp f₁) tuple_x e.symm
  have j : ∀ x, ω₁ (π₁ x) = ρ₁ (π x) := DFunLike.congr_fun card_le_two_pow_T
  obtain ⟨T, τ, l, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := complement_mul_mu w ex el k_leq_R_bound (((shift_odd_indexed_linear_map p W m U₁ w).2 V₁ ω₁ k_leq_R_bound).2.2.1 d1 F₁.domain_nontrivial).1 C etale_and_subring
    (mod_p_map (ρ₁.comp y)) fun v n => ((Subring.closure_le (t := ((mk _).comp ω₁).range.comap (mod_p_map (ρ₁.comp y)))).2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨o, ho⟩ := (isUnit_of_dvd_unit (map_dvd π₁ (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) u1).exists_left_inv
      have := (map_dvd_2 ρ₁ (t2 i)).mul_left (ω₁ o)
      rw [map_sub, map_mul, ← j, ← j, mul_sub, ← mul_assoc, ← map_mul, ho, map_one, one_mul, ← map_mul] at this
      exact ⟨_, (same_relation_implies_coprime_ratio.2 this).symm⟩) (le n)).imp fun _ => Eq.symm
  obtain ⟨f₂, rfl, bracket_mul_vec_commute_phi⟩ := lifting_ring_hom_adic_complete el w.1 T.pad ((g_inverse_lipschitz p W m U₁ w).1 T τ g1) s action_preserves_C tuple_x (x := f₁) (F := F₁.comp l)
    (by rw [RingHom.comp_assoc, g2, c1]) fun v => (analytic_zeta_polynomial_dependence_result (((mk _).comp β).range.comap (mod_p_map F₁))
      (fun u => ⟨f₁ u, congrArg (mk _) (DFunLike.congr_fun c1 u).symm⟩) (fun u => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact (h u).imp fun _ n => (same_relation_implies_coprime_ratio.2 n).symm) v).imp fun _ => Eq.symm
  obtain ⟨U₂, π₂, f₃, i_two_ge_one, inv_gamma_mul_eq_one, rfl⟩ := swap_sum_components w e1 action_preserves_C q f₂
  obtain ⟨V₂, ρ₂, ω, delta_x_expansion_sum, delta_eq_difference, h_main_implication, n0_times_c0_cubed_bound⟩ := prod_card_bound w quarter_min g_inverse_lipschitz (of_commute_condition g1 k_leq_R_bound g2) i_two_ge_one
  obtain ⟨F₂, -⟩ := n0_times_c0_cubed_bound B F₁ (β.comp f₃) tuple_x bracket_mul_vec_commute_phi
  have j' : ∀ x, ω (π₂ x) = ρ₂ (l x) := DFunLike.congr_fun h_main_implication
  exact ⟨U₂, V₂, π₂.comp (τ.comp π₁), ρ₂.comp ρ₁, ω, f₃, (a1.comp g1).comp i_two_ge_one, bound_iterated.comp delta_x_expansion_sum, delta_eq_difference, inv_gamma_mul_eq_one, F₂.domain_nontrivial,
    RingHom.ext fun u => ((j' _).trans (congrArg ρ₂ ((DFunLike.congr_fun g2 _).trans (j u)))).symm, rfl,
    fun u => (eta2_over_eta3_cubed (mk _ u)).elim fun v n => ⟨π₂ v, by rw [j']; exact map_sub ρ₂ _ _ ▸ map_dvd_2 ρ₂ (same_relation_implies_coprime_ratio.1 n)⟩⟩
theorem algebraic_element_transfer [Algebra A B] (i : Function.Injective (algebraMap A B)) {Z : Subring A} {x : R →+* A} (h : ∀ r, x r ∈ Z) {u : A}
    (k : IsAlgebraic ((algebraMap A B).comp x).range (algebraMap A B u)) : IsAlgebraic Z u := by
  obtain ⟨θ, e⟩ := E_diag_sandwich_identity (algebraMap Z B) (i.comp Subtype.val_injective) ((algebraMap A B).comp x).range.subtype
    (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, h r⟩, rfl⟩)
  exact (isAlgebraic_algebraMap_iff i).1 (k.ringHom_of_comp_eq θ (RingHom.id B) (.of_comp (f := algebraMap Z B) (by
    rw [← RingHom.coe_comp, e]; exact Subtype.val_injective)) e)
theorem algebraic_matrix_entries_from_det [IsDomain B] {n : ℕ} {Z : Subring B} (h : ∀ a, β a ∈ Z) {g : sq_matrix n B} {k : sq_matrix n A} (d : β k.det ≠ 0)
    (a : ∀ i j, IsAlgebraic Z ((g * k.map β) i j)) (i j) : IsAlgebraic Z (g i j) := by
  have u : ∀ a, IsAlgebraic Z (β a) := fun a => isAlgebraic_algebraMap (⟨_, h a⟩ : Z)
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero d) (u _) ?_
  rw [show β k.det * g i j = (g * k.map β * k.adjugate.map β) i j by
    rw [mul_assoc, show k.adjugate.map β = (k.map β).adjugate from β.map_adjugate k, mul_adjugate, mul_smul_comm, mul_one, β.map_det]
    rfl, Matrix.mul_apply]
  exact sum_mem (S := Subalgebra.algebraicClosure Z B) fun l _ => (a i l).mul (u _)
theorem vector_x {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ} {g : sq_matrix n A} (h : ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) : strict_weight_vanishing H μ g :=
  fun i j c => by_contra fun z => c.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (h i j z).2))
def strong_regular_det_property : Prop := uniform_predicate_for_all_primes fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], p_adic_complete_regular p A → filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ lattice_relation_data p H μ σ N,
  strict_weight_vanishing H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem height_inv_real_le_two : strong_regular_det_property := fun _ _ H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.scaled_matrix_entry_expansion),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.scaled_matrix_entry_expansion), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.uniform_ball i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from algebraic_group_decomposition.ad_single_basis_image i] at this
      rw [algebraic_group_decomposition.ad_single_basis_image]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (vector_x fun i j => not_imp_comm.1 ((γ.group_G_le_weight_submonoid h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, map_ring_homomorphism, diagonal_twist, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (is_unit_det_of_is_unit ((γ.G_is_in_domain h).1.map j.mapMatrix)).isRegular⟩

end almost_complex_lattice_automorphic.pade_approximation_main.adic_lifting_conditions
