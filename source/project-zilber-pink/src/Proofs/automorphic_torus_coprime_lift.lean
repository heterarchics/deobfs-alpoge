import Proofs.filtration_automorphism_property
import Proofs.prime_divisibility_filtration

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.X congruence_adic_lifting IsLocalRing
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open algebraic_group_decomposition (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U V : presentation_data_pade_approximation_main p W m} {H : frobenius_lift_framework.graded_structure n l}
theorem divisibility_lift_existence (w : growth_condition_siegel_parabolic_covering p W) (twisted_eval_hom : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) (el : formal_etale_algebraic_uniqueness) {π} (a : parabolic_automorphism_structure U V π) (proper_subgroup_existence : π.Finite) {𝒪 : Set (V.S →+* W)} {y} (s : y ∈ U.poly_degree_bound_structure)
    (h : ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z (π f)) → (p : W) ∣ y f) : ∃ z ∈ V.poly_degree_bound_structure, z.comp π = y ∧ ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z f) → (p : W) ∣ z f := by
  algebraize [π]
  have := w.2.2.1.isPrime
  obtain ⟨Q, q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((project_onto_lie_g p W).comap y) (⨅ z ∈ 𝒪, (project_onto_lie_g p W).comap z) fun f k =>
    mem_span_singleton.2 (h f fun z o => mem_span_singleton.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 k z) o))
  obtain ⟨𝔪, max_bound_bounded_arithmetic_instances_3_2, le⟩ := Q.exists_le_maximal hq.ne_top
  obtain ⟨z, sz, rfl⟩ := (twisted_eval_hom p W m V w).2.2.1 𝔪 max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨z', ⟨u, v⟩, -⟩ := el p _ _ W π w.1 V.pad ((g_inverse_lipschitz p W m U w).1 V π a) _ w.2.1.2 (mem_span_singleton_self _) y ((mk _).comp z)
    (RingHom.ext fun f => Ideal.Quotient.eq.2 (by
      have : z (π _) ∈ project_onto_lie_g p W := le (e.ge (show y (f - U.j (y f)) ∈ project_onto_lie_g p W by
        rw [map_sub, show y (U.j _) = _ from DFunLike.congr_fun s _]; exact (sub_self (y f)).symm ▸ zero_mem _))
      rwa [map_sub, map_sub, show z (π (U.j _)) = _ from DFunLike.congr_fun ((a.pair_element z).trans sz) _] at this))
  exact ⟨z', (a.pair_element z').symm.trans (v ▸ s), v, fun f k => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun u f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (q (Ideal.mem_iInf.2 fun z => Ideal.mem_iInf.2 fun o =>
      mem_span_singleton.2 (k z o)))))))⟩
theorem exists_commute (δ : algebraic_group_decomposition.differential_order.graded_hopf_algebra_structure H A) {π g : sq_matrix n A} (h : ∀ y, Commute π (ad H.L A y)) (m : g ∈ G H ⊤ ⊤) : Commute π g := by
  refine algebraic_group_decomposition.differential_order.induction_on_G (P := Commute π) (fun u _ => Matrix.ext fun a b => ?_) (fun i _ _ a _ => ((Commute.one_right π).add_right
    ((h _).smul_right a)).add_right (((h _).pow_right 2).smul_right _)) (fun _ _ => Commute.mul_right) m
  rw [algebraic_group_decomposition.differential_order.diagonal_torus_element_root_group_frobenius, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a = H.wt b
  · rw [c]
  obtain ⟨k, c⟩ := Function.ne_iff.1 c
  obtain ⟨y, e⟩ := δ.ad_surjective (algebraic_group_decomposition.ad_commutes_with_diag (Pi.single k 1))
  have := congrFun₂ (e ▸ h y).eq a b
  simp only [algebraic_group_decomposition.digit_weighted_with_piecewise_gamma, mul_diagonal, diagonal_mul, dotProduct_single, mul_one] at this
  rw [(δ.sep a b k (sub_ne_zero.2 c)).mul_right_eq_zero.1 (show _ * π a b = 0 by push_cast; linear_combination -this), mul_zero, mul_zero]
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' M : ℕ} {a : partition_data e L} {c : partition_data e L'} {θ : sq_matrix D.n ℚ}
  {y : vec_2 D.n ℝ} {E : symplectic_change_of_basis e}
theorem from_automorphic_torus_weight {S} (h : matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 S θ) : matroid_structure_entropy_decomposition_determinant_4 D p θ := let ⟨j, h⟩ := h.1
  ⟨_, (((hasDerivAt_product_scaled (p := p)).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.eq_on_X_from_aeq.2.2.1)).symm).pow_left j, h⟩
theorem existence_of_unit_sum_pair (eps : etale_standard_property) (ha : a ∈ e.𝒜 L) : ∃ (n : ℕ) (u v : Fin n → a.R), (∀ x : a.R →+* e.w.V, IsUnit (∑ l, x (u l) * x (v l))) ∧
    ∀ x x' y E E', a.is_pull_family x y E → a.is_pull_family x' y E' → IsUnit (∑ l, x (u l) * x' (v l)) → x = x' := by
  obtain ⟨i, f, co, -⟩ := e.full_system_cond.fn L a ha
  obtain ⟨h, m, etale_and_subring⟩ := e.full_system_cond.eta L a ha i f co
  obtain ⟨n, u, v, s, t⟩ := eps _ _ _ etale_and_subring
  choose u' hu using fun l => Ideal.Quotient.mk_surjective (u l)
  choose v' boolean_component_weight using fun l => Ideal.Quotient.mk_surjective (v l)
  let r : (a.R →+* e.w.V) → a.R ⧸ project_onto_lie_g p a.R →+* ResidueField e.w.V := fun x =>
    Ideal.quotientMap _ x (span_le_comap_of_mem x (map_natCast x p ▸ p_in_maximal_ideal_adic_topology_tale_lifting e.toLoc))
  have k : ∀ x x' : a.R →+* e.w.V, residue _ (∑ l, x (u' l) * x' (v' l)) = ∑ l, r x (u l) * r x' (v l) := fun x x' => by
    simp only [map_sum, map_mul, ← hu, ← boolean_component_weight]; rfl
  refine ⟨n, u', v', fun x => (residue_ne_zero_iff_isUnit _).1 (by
    rw [k]; simp only [← map_mul (r x), ← map_sum (r x)]; rw [s, map_one]; exact one_ne_zero), fun x x' y E E' o o' z => joint_condition_transfer o' o (fun g => ?_) |>.symm⟩
  have b : Set.EqOn (r x) (r x') (Set.range fun j => mk _ (f j)) := Set.forall_mem_range.2 fun j =>
    congrArg (residue _) (Subtype.ext (((co _ _ _ o).2 j).trans ((co _ _ _ o').2 j).symm))
  exact Ideal.Quotient.eq.1 (sub_eq_zero.1 ((k x x' ▸ z.map (residue _)).mul_right_eq_zero.1 (t _ (r x) (r x') (RingHom.ext fun g =>
    RingHom.eqOn_set_closure (Set.insert_subset (congrArg (fun u : _ˣ => u⁻¹.1) (Units.ext (RingHom.eqOn_set_closure b m) :
      Units.map (r x).toMonoidHom h = Units.map (r x').toMonoidHom h)) b) g.2) (mk _ g))))
variable (a) in
def good_bound_structure_approximation_hypotheses_valuation_definitions (ξ : a.R →+* e.w.V) (θ : sq_matrix D.n ℚ) : Prop := ∃ ω Γ, IsUnit (ξ ω) ∧ weight_condition_and_lattice_diff e.H ⊤ Γ ∧ ∀ x y E, a.is_pull_family x y E → transpose_2 θ y = y → IsUnit (x ω) →
  E * le_pow_base_bound θ = (Γ.map x).map e.w.V.subtype * E
theorem gl_inverse_transfer (g : GL (Fin e.s.N) c.R) {x : c.R →+* e.w.V} {Γ : sq_matrix e.s.N c.R} (h : (g.1.map x).map e.w.V.subtype * E * le_pow_base_bound θ =
    (Γ.map x).map e.w.V.subtype * E) : E * le_pow_base_bound θ = ((g⁻¹.1 * Γ).map x).map e.w.V.subtype * E := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, unit_mul_inv_left, map_one_eq_one_congruence_adic_lifting,
    Matrix.one_mul]
namespace enhanced_hypothesis_with_factorial_unit
variable (κ : enhanced_hypothesis_with_factorial_unit e)
include κ
theorem deep (eps : etale_standard_property) (i : matrix_degree_bounded.has_good_index e.w 𝒞 y) {s : Set (sq_matrix D.n ℚ)} (f : s.Finite) : (∀ θ ∈ s, matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ y = y) →
    ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ ξ E, a.is_pull_family ξ y E ∧ ∀ θ ∈ s, good_bound_structure_approximation_hypotheses_valuation_definitions a ξ θ := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact fun _ => let ⟨a, m, ξ, E, o⟩ := e.full_system_cond.cover 1 y (Nat.coprime_one_left p) i
      ⟨1, Nat.coprime_one_left p, a, m, ξ, E, o, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert]
    rintro ⟨h, h'⟩
    obtain ⟨M, countable_mv_polynomial, a, ha, ξ, E, o, q⟩ := ih h'
    obtain ⟨M', c', c, hc, η, g, η', g', ζ, E', o₁, o₂, rfl, e₂, gamma_bound_to_self_bound⟩ := κ.matrix_image countable_mv_polynomial ha o h.1 h.2
    have gi := inv_eq_right_inv g.mul_inv ▸ action_inverse_id (over_implies_top_bound o₁)
    refine ⟨M', c', c, hc, ζ, E', gamma_bound_to_self_bound, Set.forall_mem_insert.2 ⟨?_, fun θ m => ?_⟩⟩
    · obtain ⟨n, u, v, s, t⟩ := existence_of_unit_sum_pair eps ha
      have k : ∀ x : c.R →+* e.w.V, x (∑ l, η (u l) * η' (v l)) = ∑ l, x.comp η (u l) * x.comp η' (v l) := by simp
      refine ⟨∑ l, η (u l) * η' (v l), _, by rw [k, e₂]; exact s _, bounded_mul_F gi (over_implies_top_bound o₂), fun x y E o f z => gl_inverse_transfer g ?_⟩
      obtain ⟨E₂, w, w'⟩ := pullback_existence_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three o₂ o
      have r := over_trivial_alpha κ.p_gt_three m_divisible_by_three o₁ o
      rw [f] at w
      rw [t _ _ _ _ _ r w (k x ▸ z)] at r
      rw [← w', uniqueness_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three w r]
    obtain ⟨ω, Γ, u, b, t⟩ := q θ m
    exact ⟨η ω, _, u, bounded_mul_F gi (bounded_mul_F (map_weight_support_and_adic_conditions_3 b η) (over_implies_top_bound o₁)), fun x y E o f z => gl_inverse_transfer g (by
      rw [t _ _ _ (over_trivial_alpha κ.p_gt_three m_divisible_by_three o₁ o) f z, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]; rfl)⟩
theorem Q_to_B {w : e.W} (h : IsUnit (e.ι w)) : ¬ (p : e.W) ∣ w := fun d => p_in_maximal_ideal_adic_topology_tale_lifting e.toLoc (isUnit_of_dvd_unit (map_dvd_2 e.ι d) h)
end enhanced_hypothesis_with_factorial_unit

end almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
