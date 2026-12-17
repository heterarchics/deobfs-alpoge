import Proofs.local_global_transfer
import Proofs.adic_fixed_point_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition IsLocalRing
open Ideal (span mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
variable {p m : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {U V : presentation_data_pade_approximation_main p W m}

section
variable (U) (𝒪 : Set (U.S →+* W))
def divisibility_at_point (f : U.S) : Prop := ∀ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 → (p : W) ∣ z f
def compatible_subring_structure (z : U.S →+* W) : Prop := ∀ f, divisibility_at_point U 𝒪 f → (p : W) ∣ z f
def bounded_valuation_data (z : U.S →+* W) : Prop := ∃ h, ¬ (p : W) ∣ z h ∧ ∀ f, divisibility_at_point U 𝒪 f → (p : U.S) ∣ h * f
variable {U 𝒪} {𝒪' : Set (U.S →+* W)} {z : U.S →+* W}
theorem probability_x (q : (project_onto_lie_g p A).IsPrime) {a b : A} (h : (p : A) ∣ a * b) (k : ¬ (p : A) ∣ a) : (p : A) ∣ b :=
  mem_span_singleton.1 ((q.mem_or_mem (mem_span_singleton.2 h)).resolve_left (mt mem_span_singleton.1 k))
theorem compatible_subring_structure.ex (c : compatible_subring_structure U 𝒪 z) {h} (k : ¬ (p : W) ∣ z h) : ∃ y ∈ U.poly_degree_bound_structure, y ∈ 𝒪 ∧ ¬ (p : W) ∣ y h :=
  by_contra fun n => k (c h fun y s o => by_contra fun u => n ⟨y, s, o, u⟩)
theorem compatible_subring_structure.meet_ladder (c : compatible_subring_structure U 𝒪 z) : bounded_valuation_data U 𝒪' z → ∃ y ∈ U.poly_degree_bound_structure, y ∈ 𝒪 ∧ bounded_valuation_data U 𝒪' y := fun ⟨h, a, b⟩ =>
  let ⟨y, s, o, u⟩ := c.ex a; ⟨y, s, o, h, u, b⟩
variable (w : growth_condition_siegel_parabolic_covering p W)
include w
theorem bounded_valuation_data.definable_x : bounded_valuation_data U 𝒪 z → compatible_subring_structure U 𝒪 z := fun ⟨_, a, b⟩ f v => probability_x w.2.2.1.isPrime (map_mul z _ f ▸ map_dvd_2 z (b f v)) a
variable (twisted_eval_hom : p_henselian_ring_conditions)
include twisted_eval_hom
theorem co (z : U.S →+* W) : ∃ ε, ∃ P : Ideal U.S, ¬ (p : W) ∣ z ε ∧ P.IsPrime ∧ ∀ f, f ∈ P ↔ (p : U.S) ∣ ε * f := by
  obtain ⟨-, -, -, -, -, n, ε, o, q⟩ := twisted_eval_hom p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ project_onto_lie_g p W := not_forall.1 fun h => w.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  exact ⟨ε i, _, mt mem_span_singleton.2 hi, q i, fun f => Ideal.mem_span_pair.trans ⟨fun ⟨a, b, e⟩ =>
    ⟨ε i * a, by linear_combination (-ε i) * e - b * (o.idem i).eq⟩, fun ⟨c, e⟩ => ⟨c, f, by linear_combination -e⟩⟩⟩
theorem compatible_subring_structure.closure_implies_universe_membership (c : compatible_subring_structure U 𝒪' z) (k : ∀ y ∈ U.poly_degree_bound_structure, y ∈ 𝒪' → bounded_valuation_data U 𝒪 y) : bounded_valuation_data U 𝒪 z := by
  obtain ⟨ε, P, a, q, e⟩ := co w twisted_eval_hom z
  obtain ⟨y, s, o, u⟩ := c.ex a
  obtain ⟨h, b, d⟩ := k y s o
  exact ⟨ε, a, fun f v => (e f).1 ((q.mem_or_mem ((e _).2 ((d f v).mul_left ε))).resolve_left fun t =>
    b (probability_x w.2.2.1.isPrime (map_mul y ε h ▸ map_dvd_2 y ((e h).1 t)) u))⟩
theorem fin {ι : Type} [Fintype ι] {𝒪 : ι → Set (U.S →+* W)} (d : U.is_clearable_by_scaling {y | ∃ i, y ∈ 𝒪 i}) (z : U.S →+* W) : ∃ i, bounded_valuation_data U (𝒪 i) z := by
  obtain ⟨ε, P, a, q, e⟩ := co w twisted_eval_hom z
  by_contra n
  choose f v u using fun i => show ∃ f, divisibility_at_point U (𝒪 i) f ∧ f ∉ P from by_contra fun t =>
    n ⟨i, ε, a, fun f v => (e f).1 (by_contra fun s => t ⟨f, v, s⟩)⟩
  obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 ((e (∏ i, f i)).2 ((d _ fun y s ⟨i, o⟩ =>
    (v i y s o).trans (map_dvd y (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))).mul_left ε))
  exact u i h
variable (shift_odd_indexed_linear_map : p_henselian_extension_completeness) {π : U.S →+* V.S} (a : parabolic_automorphism_structure U V π) {y : V.S →+* W}
include shift_odd_indexed_linear_map a
theorem pull : bounded_valuation_data U 𝒪 (y.comp π) → bounded_valuation_data V {z | z.comp π ∈ 𝒪} y := fun ⟨h, b, c⟩ => ⟨π h, b, fun f v =>
  ((shift_odd_indexed_linear_map p W m U w).2 V π a).1 {z | z ∈ 𝒪 ∨ (p : W) ∣ z h} (fun g k => (twisted_eval_hom p W m U w).2.2.2.1 g fun z s _ => by_contra fun n =>
    n (k z s (.inr (probability_x w.2.2.1.isPrime (by
      rw [← map_mul, mul_comm]; exact map_dvd_2 z (c g fun z s o => k z s (.inl o))) n)))) _ fun z s o => by
    rw [map_mul]
    exact o.elim (fun o => (v z s o).mul_left _) fun o => o.mul_right _⟩
theorem push (d : V.data_structure_height_bounds_and_theta_series_approximation) {𝒬} (k : ∀ z ∈ V.poly_degree_bound_structure, z ∈ 𝒬 → z.comp π ∈ 𝒪) : bounded_valuation_data V 𝒬 y → bounded_valuation_data U 𝒪 (y.comp π) := fun ⟨h, b, c⟩ => by
  obtain ⟨ε, P, u, q, e⟩ := co w twisted_eval_hom (y.comp π)
  have i := (e p).2 (dvd_mul_left _ _)
  obtain ⟨Q, -, -, rfl⟩ := ((shift_odd_indexed_linear_map p W m U w).2 V π a).2.2.2 P _ q d i fun f t =>
    mem_span_singleton.2 (probability_x d (map_mul π ε f ▸ map_dvd_2 π ((e f).1 t)) (mt (map_dvd_2 y) u))
  exact ⟨ε, u, fun f v => (e f).1 (Q.mem_of_dvd (probability_x d (c (π f) fun z s o => v _ ((a.pair_element z).trans s) (k z s o)) (mt (map_dvd_2 y) b))
    (map_natCast π p ▸ i))⟩
end

section
variable (el : formal_etale_algebraic_uniqueness) (eps : etale_standard_property) [IsLocalRing A] (P : p_adic_complete_regular p A)
include P
theorem pm : project_onto_lie_g p A ≤ maximalIdeal A := haveI := P.2
  (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
include el eps
theorem is_lift_unique (hp : p.Prime) {η : R →+* S} (c : p_adic_complete_regular p S) (t : induces_etale_map_mod_p p η) {x y : S →+* A} (e : x.comp η = y.comp η)
    (r : (residue A).comp x = (residue A).comp y) : x = y := by
  refine (el p R S A η hp c t _ P.2 (mem_span_singleton_self _) (y.comp η) ((mk _).comp y) rfl).unique ⟨RingHom.ext fun s => ?_, e⟩ ⟨rfl, rfl⟩
  obtain ⟨f, f1, f2⟩ := t
  obtain ⟨n, a, b, ad_orthogonality, h⟩ := eps _ _ f f1
  let q := fun x : S →+* A => Ideal.quotientMap (project_onto_lie_g p A) x (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one x)
  let ρ : A ⧸ project_onto_lie_g p A →+* ResidueField A := Ideal.Quotient.factor (pm P)
  have r' : ρ.comp (q y) = ρ.comp (q x) := Ideal.Quotient.ringHom_ext r.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (∑ l, q x (a l) * q y (b l))
  have : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by
    have : ρ (mk _ u) = ρ.comp (q x) (∑ l, a l * b l) := by
      rw [hu, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, ← DFunLike.congr_fun r' (b l)]; rfl
    rw [ad_orthogonality, map_one] at this
    exact ne_of_eq_of_ne this one_ne_zero)
  exact sub_eq_zero.1 ((hu ▸ this.map (mk _)).mul_right_eq_zero.1 (h _ (q x) (q y) (Ideal.Quotient.ringHom_ext (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, f2]; exact congrArg (mk _).comp e)) (mk _ s)))
theorem factor_through_distinguished (w : growth_condition_siegel_parabolic_covering p W) (twisted_eval_hom : p_henselian_ring_conditions) {ι : W →+* A} (s : ∀ x, ∃ a, x - ι a ∈ maximalIdeal A) {y : U.S →+* A} (j : y.comp U.j = ι)
    {τ : Fin m → W} (t : ∀ i, y (U.t i) = ι (τ i)) : ∃ z ∈ U.poly_degree_bound_structure, y = ι.comp z := by
  have j' : ∀ a, y (U.j a) = ι a := DFunLike.congr_fun j
  obtain ⟨x, x1, c0_prime_bound⟩ := (twisted_eval_hom p W m U w).2.2.1 _ (RingHom.ker_isMaximal_of_surjective ((residue A).comp y) fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, h⟩ := s c
    exact ⟨U.j a, (congrArg (residue A) (j' a)).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have n0_times_c0_cubed_bound : ∀ a, x (U.j a) = a := DFunLike.congr_fun x1
  have k : ∀ f a, residue A (y f) = residue A (ι a) ↔ mk (project_onto_lie_g p W) (x f) = mk _ a := fun f a => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub, ← j', ← map_sub]
    simpa only [Ideal.mem_comap, map_sub x, n0_times_c0_cubed_bound, RingHom.mem_ker, RingHom.comp_apply] using SetLike.ext_iff.1 c0_prime_bound (f - U.j a)
  obtain ⟨z, ⟨integer_matrix_one, total_scale⟩, -⟩ := el p _ _ W _ w.1 U.pad U.etale_and_subring _ w.2.1.2 (mem_span_singleton_self _) (MvPolynomial.eval τ) ((mk _).comp x)
    (MvPolynomial.ringHom_ext (fun a => by simp [n0_times_c0_cubed_bound]) fun i => by simpa using (k _ _).1 (congrArg _ (t i)))
  refine ⟨z, RingHom.ext fun a => by simpa using DFunLike.congr_fun total_scale (.C a), is_lift_unique el eps P w.1 U.pad U.etale_and_subring ?_
    (RingHom.ext fun f => (k f _).2 (DFunLike.congr_fun integer_matrix_one f).symm)⟩
  rw [RingHom.comp_assoc, total_scale]
  exact MvPolynomial.ringHom_ext (fun a => by simp [j']) fun i => by simp [t]
end

theorem int (hp : p.Prime) (r : IsRegular (p : A)) (q : (project_onto_lie_g p A).IsPrime) {φ : A →+* A} (l : Lift p φ) (s k : ℕ) :
    ∀ y, (p : A) ^ k ∣ y - p ^ s * φ y → ∃ a : ℤ, (p : A) ^ k ∣ y - a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro y ⟨c, h⟩
    obtain ⟨a, ⟨x, u⟩, v⟩ : ∃ a : ℤ, (p : A) ∣ y - a ∧ (a : A) = p ^ s * a := by
      rcases s with _ | s
      · have := Fact.mk hp
        have : CharP (project_onto_lie_g p A).ResidueField p := (CharP.charP_iff_prime_eq_zero hp).2 (by
          rw [← map_natCast (algebraMap A _), Ideal.algebraMap_residueField_eq_zero]; exact mem_span_singleton_self _)
        obtain ⟨a, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap A (project_onto_lie_g p A).ResidueField y)).2 (by
          obtain ⟨d, t⟩ := mem_span_singleton.1 (l y)
          rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
          exact mem_span_singleton.2 ⟨-d - p ^ k * c, by linear_combination -t - h⟩))
        exact ⟨a, mem_span_singleton.1 (Ideal.algebraMap_residueField_eq_zero.1 (by rw [map_sub, map_intCast, e, sub_self])), by simp⟩
      exact ⟨0, ⟨p ^ s * φ y + p ^ k * c, by push_cast; linear_combination h⟩, by simp⟩
    have u' := congrArg φ u
    rw [map_sub, map_intCast, map_mul, map_natCast] at u'
    obtain ⟨b, d, e⟩ := ih x ⟨c, r.1 (show (p : A) * _ = p * _ by linear_combination h - u + p ^ s * u' - v)⟩
    exact ⟨a + p * b, d, by push_cast; linear_combination u + p * e⟩

variable {n l k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {g g' g'' f f' G G' ε : sq_matrix n A} {φ : A →+* A}
theorem equiv_iff_matrix_eq : has_relatively_compact_range p k g g' ↔ (mk (span {(p : A) ^ k})).mapMatrix g = (mk (span {(p : A) ^ k})).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j), fun h i j => Ideal.Quotient.eq.1 (congrFun₂ h i j)⟩
theorem equiv_refl_divisibility_relation_filtration (h : g = g') : has_relatively_compact_range p k g g' := equiv_iff_matrix_eq.2 (congrArg _ h)
theorem equiv_symm_divisibility_relation_filtration (h : has_relatively_compact_range p k g g') : has_relatively_compact_range p k g' g := equiv_iff_matrix_eq.2 (equiv_iff_matrix_eq.1 h).symm
theorem equiv_trans_divisibility_relation_filtration (h : has_relatively_compact_range p k g g') (h' : has_relatively_compact_range p k g' g'') : has_relatively_compact_range p k g g'' := equiv_iff_matrix_eq.2 ((equiv_iff_matrix_eq.1 h).trans (equiv_iff_matrix_eq.1 h'))
theorem equiv_mul_left_x (f) (h : has_relatively_compact_range p k g g') : has_relatively_compact_range p k (f * g) (f * g') := equiv_iff_matrix_eq.2 (by rw [map_mul, map_mul, equiv_iff_matrix_eq.1 h])
theorem equiv_mul_right_x (f) (h : has_relatively_compact_range p k g g') : has_relatively_compact_range p k (g * f) (g' * f) := equiv_iff_matrix_eq.2 (by rw [map_mul, map_mul, equiv_iff_matrix_eq.1 h])
theorem prod_X_sub_C_map (z : A →+* B) (h : has_relatively_compact_range p k g g') : has_relatively_compact_range p k (g.map z) (g'.map z) := fun i j =>
  mem_span_singleton.2 ((computable_pred_nat_dvd z (mem_span_singleton.1 (h i j))).trans (map_sub z (g i j) (g' i j)).dvd)
theorem z_in_valuation_subring (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) {i j} (z : g i j ≠ 0) : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ :=
  sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (a.2 i j z).2)
theorem filtration_implies_integrality (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) : strict_weight_vanishing H μ g := fun _ _ h => by_contra fun z => h.ne (z_in_valuation_subring a z)
theorem filtration_commutes_with_diagonal (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) : weight_condition_commute_frobenius p H μ A * g = g * weight_condition_commute_frobenius p H μ A := Matrix.ext fun i j => by
  rw [weight_condition_commute_frobenius, mul_diagonal, diagonal_mul]
  by_cases z : g i j = 0
  · simp [z]
  rw [z_in_valuation_subring a z, mul_comm]
theorem level_k_implies_integrality : weight_data_structure_analytic_structural_axioms p H μ k G → strict_weight_vanishing H μ G := fun ⟨_, a, _, e⟩ => e ▸ relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (filtration_implies_integrality a)
theorem diagonal_at_level_k : weight_data_structure_analytic_structural_axioms p H μ k (weight_condition_commute_frobenius p H μ A) := ⟨1, one_weight_support_and_adic_conditions, equiv_refl_divisibility_relation_filtration rfl, (mul_one _).symm⟩
theorem level_k_map_ring_hom (z : A →+* B) : weight_data_structure_analytic_structural_axioms p H μ k G → weight_data_structure_analytic_structural_axioms p H μ k (G.map z) := fun ⟨_, a, c, e⟩ =>
  ⟨_, map_weight_support_and_adic_conditions_3 a z, equiv_trans_divisibility_relation_filtration (prod_X_sub_C_map z c) (equiv_refl_divisibility_relation_filtration (map_one z.mapMatrix)), by rw [e, Matrix.map_mul, map_weight_support_and_adic_conditions_4]⟩
theorem level_k_conjugation (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) : weight_data_structure_analytic_structural_axioms p H μ k G → weight_data_structure_analytic_structural_axioms p H μ k (g * G * g⁻¹) := fun ⟨_, b, c, e⟩ =>
  ⟨_, bounded_mul_F (bounded_mul_F a b) (action_inverse_id a), equiv_trans_divisibility_relation_filtration (equiv_mul_right_x _ (equiv_mul_left_x _ c)) (equiv_refl_divisibility_relation_filtration (by rw [mul_one, mul_nonsing_inv _ (bounded_det_F a)])), by
    simp only [e, ← mul_assoc, filtration_commutes_with_diagonal a]⟩
theorem commute_with_element (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : strict_weight_vanishing H μ f) : f * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * coprimality_of_Z_up p H μ f := Matrix.ext fun i j => by
  rw [weight_condition_commute_frobenius, mul_diagonal, diagonal_mul, coprimality_of_Z_up, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (w i); have := abs_le.1 (w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
def matrix_int_cast (A : Type) [CommRing A] (x : sq_matrix n (ZMod (p ^ k))) : sq_matrix n A := x.map fun c => ((c.cast : ℤ) : A)
theorem matrix_rank_map_invariant (z : A →+* B) (x : sq_matrix n (ZMod (p ^ k))) : (matrix_int_cast A x).map z = matrix_int_cast B x := Matrix.ext fun _ _ => map_intCast z _
variable (hp : p.Prime) (P : p_adic_complete_regular p A) (p_lifts_to_ring : Lift p φ)
include hp P p_lifts_to_ring
theorem lift_commute_and_matrix_identity (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (q : (project_onto_lie_g p A).IsPrime) (s : weight_data_structure_analytic_structural_axioms p H μ k G) (s' : weight_data_structure_analytic_structural_axioms p H μ k G') (a : strict_weight_vanishing H μ f)
    (c : commutes_with_all_tovs φ G G' f) : ∃ x : sq_matrix n (ZMod (p ^ k)), has_relatively_compact_range p k f (matrix_int_cast A x) := by
  obtain ⟨u, -, u1, rfl⟩ := s
  obtain ⟨v, -, v1, rfl⟩ := s'
  rw [commutes_with_all_tovs, ← mul_assoc, commute_with_element w (quotient_ker_map_first a φ), mul_assoc, mul_assoc] at c
  have := equiv_trans_divisibility_relation_filtration (equiv_trans_divisibility_relation_filtration (equiv_symm_divisibility_relation_filtration (equiv_mul_right_x f v1)) (equiv_refl_divisibility_relation_filtration (regular_element_cancellation_weight_support_and_adic_conditions P.1 c))) (equiv_mul_left_x _ u1)
  rw [one_mul, mul_one] at this
  choose x h using fun i j => int hp P.1 q p_lifts_to_ring _ k _ (mem_span_singleton.1 (this i j))
  refine ⟨of fun i j => x i j, fun i j => mem_span_singleton.2 ?_⟩
  have := map_dvd (Int.castRingHom A) ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i j - ZMod.cast (x i j : ZMod (p ^ k))) (p ^ k)).1 (by simp))
  simp only [Nat.cast_pow, map_pow, map_natCast, map_sub, eq_intCast] at this
  exact (dvd_add (h i j) this).trans (sub_add_sub_cancel _ _ _).dvd
variable (o : p ≠ 2) {a : matrix_inverse_data n m R} (ok : a.base_change_data p H μ ⊤) {σ : W →+* W}
include o ok
omit p_lifts_to_ring
theorem level_k_uniqueness {x} : is_eisenstein_conjugate p H a φ x G → is_eisenstein_conjugate p H a φ x G' → G = G' := fun ⟨_, t, e⟩ ⟨_, t', e'⟩ => by
  rw [e, e', ((almost_complex_lattice_automorphic.weight_decomposition_data.lift_condition_for_members ok).unique_transition_matrix hp (almost_complex_lattice_automorphic.weight_decomposition_data.prime_span_self_condition hp o P) t.1).unique t t']
theorem unit_preservation_under_map {x} (h : is_eisenstein_conjugate p H a φ x G) (u : IsUnit (restricted_submatrix_determinant H μ G)) : IsUnit (restricted_submatrix_determinant H μ (a.G.map x)) := by
  obtain ⟨Y, t, rfl⟩ := h
  have c : has_relatively_compact_range p 1 Y 1 := fun i j => mem_span_singleton.2
    ((pow_one (p : A)).symm ▸ ((almost_complex_lattice_automorphic.weight_decomposition_data.lift_condition_for_members ok).implies_conditions hp (almost_complex_lattice_automorphic.weight_decomposition_data.prime_span_self_condition hp o P) t.1 t).2 i j)
  refine isUnit_of_isUnit_mod_p_pow P.2 u (pow_one (p : A) ▸ mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← map_commutes_with_special_element, ← map_commutes_with_special_element]
  exact congrArg _ (equiv_iff_matrix_eq.1 (equiv_trans_divisibility_relation_filtration (equiv_refl_divisibility_relation_filtration (one_mul _).symm) (equiv_mul_right_x _ (equiv_symm_divisibility_relation_filtration c))))
theorem compatibility_of_ring_hom_under_morphism (I : lifting_data_pade_approximation_main p H μ σ k a U) {z : U.S →+* A} (h : is_eisenstein_conjugate p H a φ (z.comp I.x) G) (e : z.comp I.c.φ = φ.comp z) :
    commutes_with_all_tovs φ G (I.c.G.map z) (I.e.map z) :=
  let ⟨_, b, c⟩ := I.fr.2.2.2
  level_k_uniqueness hp P o ok (hasse_deriv_transport_ring_hom b e) h ▸ relation_map_ring_homomorphism c e

end almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
