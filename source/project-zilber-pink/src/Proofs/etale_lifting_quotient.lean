import Proofs.local_global_transfer
import Proofs.congruence_adic_completion
import Proofs.pair_triple_doubling
import Proofs.derivation_levi_rule
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition TensorProduct
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' : presentation_data_pade_approximation_main p W m}

theorem same_relation_implies_coprime_ratio {a b : A} : mk (project_onto_lie_g p A) a = mk (project_onto_lie_g p A) b ↔ (p : A) ∣ a - b := Ideal.Quotient.eq.trans mem_span_singleton
abbrev mod_p_map (f : A →+* B) : A ⧸ project_onto_lie_g p A →+* B ⧸ project_onto_lie_g p B := Ideal.quotientMap _ f (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one f)
theorem E_diag_sandwich_identity (i : A →+* B) (h : Function.Injective i) (F : S →+* B) (k : ∀ v, F v ∈ i.range) : ∃ g : S →+* A, i.comp g = F :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ c => h (congrArg Subtype.val c), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp (F.codRestrict _ k), RingHom.ext fun v => congrArg Subtype.val (e.apply_symm_apply ⟨F v, k v⟩)⟩
theorem bounded_factorial_instance {β : A →+* B} (s : truncation_cone_approximation p β) (F : S →+* B ⧸ project_onto_lie_g p B) (k : ∀ v, ∃ a, F v = mk _ (β a)) :
    ∃ g : S →+* A ⧸ project_onto_lie_g p A, (mod_p_map β).comp g = F :=
  E_diag_sandwich_identity _ (Ideal.quotientMap_injective' (f := β) (I := project_onto_lie_g p B) (J := project_onto_lie_g p A) fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) F fun v =>
    (k v).elim fun a e => ⟨mk _ a, e.symm⟩
theorem etale_lifting_mod_p {i : A →+* B} {f : A ⧸ project_onto_lie_g p A →+* S} {q : B →+* S} (h : f.Etale) (s : Function.Surjective q)
    (k : RingHom.ker q = project_onto_lie_g p B) (e : q.comp i = f.comp (mk _)) : induces_etale_map_mod_p p i := by
  let ε := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  exact ⟨ε.symm.toRingHom.comp f, RingHom.Etale.respectsIso.1 f ε.symm h, RingHom.ext fun a =>
    ε.symm_apply_eq.2 (DFunLike.congr_fun e a).symm⟩
theorem etale_implies_injective_etale_adic_lifting [IsDomain A] [Nontrivial B] {f : A →+* B} (h : f.Etale) : Function.Injective f := by
  algebraize [f]
  exact FaithfulSMul.algebraMap_injective A B
theorem etale_prime_ideal_trivial [IsDomain B] {f : A →+* B} (h : f.Etale) {Q : Ideal B} [Q.IsPrime] (e : Q.comap f ≤ RingHom.ker f) : Q = ⊥ := by
  algebraize [f]
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) ⊥ Q bot_le (le_antisymm (Ideal.comap_mono bot_le) e)).symm
theorem adic_cover_finite_subcover {ι : Type*} [Finite ι] (d : U.data_structure_height_bounds_and_theta_series_approximation) {𝒪} (h : U.is_clearable_by_scaling 𝒪) (T : ι → Set (U.S →+* W)) (k : ∀ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 → ∃ i, z ∈ T i) :
    ∃ i, U.is_clearable_by_scaling (T i) := by
  cases nonempty_fintype ι
  by_contra n
  simp only [not_exists, presentation_data_pade_approximation_main.is_clearable_by_scaling, not_forall] at n
  choose f a b using n
  obtain ⟨i, -, c⟩ := (Ideal.IsPrime.prod_mem_iff (hp := d)).1 (mem_span_singleton.2 (h (∏ i, f i) fun z s o => by
    obtain ⟨i, t⟩ := k z s o
    exact (a i z s t).trans (map_dvd z (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))))
  exact b i (mem_span_singleton.1 c)
theorem adic_open_nonempty (d : U.data_structure_height_bounds_and_theta_series_approximation) {𝒪} (h : U.is_clearable_by_scaling 𝒪) : ∃ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 := by
  by_contra n
  exact d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 (h 1 fun z a b => absurd ⟨z, a, b⟩ n)))
theorem adic_open_pullback {π 𝒪} (a : parabolic_automorphism_structure U V π) (s : truncation_cone_approximation p π) (h : V.is_clearable_by_scaling {z | z.comp π ∈ 𝒪}) : U.is_clearable_by_scaling 𝒪 :=
  fun f u => s f (h _ fun z b c => u (z.comp π) ((a.pair_element z).trans b) c)
variable (w : growth_condition_siegel_parabolic_covering p W)
include w
theorem adic_open_unit_intersection (d : U.data_structure_height_bounds_and_theta_series_approximation) {𝒪} (h : U.is_clearable_by_scaling 𝒪) {f} (n : ¬ (p : U.S) ∣ f) : U.is_clearable_by_scaling {z | z ∈ 𝒪 ∧ IsUnit (z f)} := fun g u =>
  mem_span_singleton.1 ((d.mem_or_mem (mem_span_singleton.2 (h (f * g) fun z s o => by
    rw [map_mul]
    by_cases c : (p : W) ∣ z f
    exacts [c.mul_right _, (u z s ⟨o, is_unit_of_not_dvd_maximal w.2.1 w.2.2.1 c⟩).mul_left _]))).resolve_left fun c => n (mem_span_singleton.1 c))
theorem unit_avoidance_subset (twisted_eval_hom : p_henselian_ring_conditions) (h : U.S) {P : Ideal U.S} (q : P.IsPrime) (n : h ∉ P) (restrict_first_coords : (p : U.S) ∈ P) (k : ∀ a ∈ P, (p : U.S) ∣ h * a) :
    ∃ (V : presentation_data_pade_approximation_main p W m) (π : _), parabolic_automorphism_structure U V π ∧ V.data_structure_height_bounds_and_theta_series_approximation ∧ IsUnit (π h) ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (project_onto_lie_g p T) T →
      IsUnit (u h) → ∃ z : V.S →+* T, z.comp π = u := by
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := (twisted_eval_hom p W m U w).2.2.2.2.1 h
  have i : ∀ a, (p : V.S) ∣ π a → a ∈ P := fun a c => (h4 a c).elim fun k c =>
    (q.mem_or_mem (P.mem_of_dvd c restrict_first_coords)).resolve_left fun u => n (q.mem_of_pow_mem _ u)
  have j : ∀ a b k, (p : V.S) ∣ π h ^ k * b - π a → a ∈ P → b ∈ project_onto_lie_g p V.S := fun a b l c u => mem_span_singleton.2
    ((h2.pow l).dvd_mul_left.1 ((dvd_sub_left (h2.dvd_mul_left.1 (map_mul π h a ▸ map_dvd_2 π (k a u)))).1 c))
  refine ⟨V, π, h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (i 1 (mem_span_singleton.1 (t.ge trivial)))), fun {a b} c => ?_⟩, h2,
    fun T _ u c t => (h5 T u c t).exists⟩
  obtain ⟨a', k, ha⟩ := h3 a
  obtain ⟨b', l, hb⟩ := h3 b
  refine (q.mem_or_mem (i (a' * b') ?_)).imp (j _ _ _ ha) (j _ _ _ hb)
  convert dvd_sub (dvd_sub ((mem_span_singleton.1 c).mul_left (π h ^ k * π h ^ l)) (ha.mul_right (π h ^ l * b))) (hb.mul_left (π a')) using 1
  rw [map_mul]; ring
theorem finite_cover_of_adic_algebras (twisted_eval_hom : p_henselian_ring_conditions) (U : presentation_data_pade_approximation_main p W m) : ∃ (n : ℕ) (ε : Fin n → U.S) (V : Fin n → presentation_data_pade_approximation_main p W m) (π : ∀ i, U.S →+* (V i).S),
    (∀ (A : Type) [CommRing A] (z : U.S →+* A), p_adic_complete_regular p A → (project_onto_lie_g p A).IsMaximal → ∃ i, IsUnit (z (ε i))) ∧ ∀ i, parabolic_automorphism_structure U (V i) (π i) ∧ (V i).data_structure_height_bounds_and_theta_series_approximation ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T),
      IsAdicComplete (project_onto_lie_g p T) T → IsUnit (u (ε i)) → ∃ z : (V i).S →+* T, z.comp (π i) = u := by
  obtain ⟨n, ε, o, pr⟩ := (twisted_eval_hom p W m U w).2.2.2.2.2
  choose V π a b _ c using fun i => unit_avoidance_subset w twisted_eval_hom (ε i) (pr i) (fun u => (pr i).ne_top (Ideal.eq_top_of_isUnit_mem _
    (add_mem (Ideal.subset_span (.inr rfl)) u) (by rw [sub_add_cancel]; exact isUnit_one))) (Ideal.subset_span (by simp)) fun a u => by
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 u
      exact ⟨ε i * x, by linear_combination (-y) * (o.idem i).eq⟩
  refine ⟨n, ε, V, π, fun A _ z q r => ?_, fun i => ⟨a i, b i, c i⟩⟩
  by_contra k
  refine r.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  rw [← map_one z, ← o.complete, map_sum]
  exact Finset.dvd_sum fun i _ => by_contra fun t => k ⟨i, is_unit_of_not_dvd_maximal q r t⟩
theorem element_membership_implies (twisted_eval_hom : p_henselian_separation_property) (d : U.data_structure_height_bounds_and_theta_series_approximation) {z θ} (s : z ∈ U.poly_degree_bound_structure) (h : U.root_system_parameters z θ) : truncation_cone_approximation p θ := fun r c => by
  obtain ⟨t, a, b⟩ := (twisted_eval_hom p W m U w z s).2 θ h r 0 (Ideal.span_mono (by simp) (mem_span_singleton.2 c))
  rw [Ideal.span_pair_comm, Ideal.span_insert_zero] at b
  exact mem_span_singleton.1 ((d.mem_or_mem b).resolve_left fun u =>
    w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one z u) a))
theorem fiber_product_of_etale_extensions (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_dual_basis) {ι : Type} (V : ι → presentation_data_pade_approximation_main p W m) (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, parabolic_automorphism_structure U (V i) (π i)) (s : Finset ι) :
    ∃ (T : presentation_data_pade_approximation_main p W m) (τ : U.S →+* T.S) (ρ : ∀ i ∈ s, (V i).S →+* T.S), parabolic_automorphism_structure U T τ ∧ (∀ i a, (ρ i a).comp (π i) = τ) ∧
      ∀ (A : Type) [CommRing A] (u : U.S →+* A) (v : ∀ i, (V i).S →+* A), IsAdicComplete (project_onto_lie_g p A) A → (∀ i, (v i).comp (π i) = u) →
        ∃ z : T.S →+* A, z.comp τ = u ∧ ∀ i a, z.comp (ρ i a) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, .id _, fun _ a => absurd a (by simp), parabolic_automorphism_structure.identity_is_polynomial_growth, by simp, fun A _ u _ _ _ => ⟨u, rfl, by simp⟩⟩
  | insert j s n ih =>
    obtain ⟨T, τ, ρ, a, b, c⟩ := ih
    obtain ⟨T', α, β, d, -, e, f⟩ := prod_card_bound w quarter_min twisted_eval_hom a (h j)
    have : ∀ i ∈ insert j s, ∃ r : (V i).S →+* T'.S, r.comp (π i) = α.comp τ ∧ ∀ (A : Type) [CommRing A] (v : ∀ i, (V i).S →+* A)
        (z : T'.S →+* A), (∀ i a, (z.comp α).comp (ρ i a) = v i) → z.comp β = v j → z.comp r = v i := fun i k => by
      rcases Finset.mem_insert.1 k with rfl | k
      exacts [⟨β, e, fun _ _ _ _ _ t => t⟩, ⟨α.comp (ρ i k), by rw [RingHom.comp_assoc, b], fun _ _ _ _ t _ => t i k⟩]
    choose r r1 r2 using this
    refine ⟨T', α.comp τ, r, a.comp d, r1, fun A _ u v k l => ?_⟩
    obtain ⟨z, integer_matrix_one, total_scale⟩ := c A u v k l
    obtain ⟨y, rfl, y2⟩ := f A z (v j) k ((l j).trans integer_matrix_one.symm)
    exact ⟨y, integer_matrix_one, fun i a => r2 i a A v y total_scale y2⟩
theorem continuous_seminorm_extension (twisted_eval_hom : p_henselian_dual_basis) (θ : U.S →+* A) (h : IsHausdorff (project_onto_lie_g p A) A) (δ : Fin m → jacobian_criterion_structure A)
    (k : ∀ i l, δ i (θ (U.t l)) = if i = l then 1 else 0) (d : jacobian_criterion_structure U.S) : ∃ d' : jacobian_criterion_structure A, ∀ f, d' (θ f) = θ (d f) := by
  obtain ⟨-, c, -, b, -⟩ := twisted_eval_hom p W m U w
  refine ⟨∑ i, θ (d (U.t i)) • δ i, fun f => ?_⟩
  rw [b A θ _ h, show d f = _ from b U.S (.id _) d U.pad.2.toIsHausdorff f, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  exact congrArg _ ((congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => θ (d (U.t i)) • δ i) Finset.univ) _).trans (by simp [k]))
theorem seminorm_vanishes_on_j (twisted_eval_hom : p_henselian_dual_basis) (θ : U.S →+* A) (h : IsHausdorff (project_onto_lie_g p A) A) (d : jacobian_criterion_structure A) (c : W) : d (θ (U.j c)) = 0 := by
  obtain ⟨-, δ, a, b, -⟩ := twisted_eval_hom p W m U w
  rw [b A θ d h]; simp [(a _).1]
theorem etale_implies_etale_adic_lifting (d : U.data_structure_height_bounds_and_theta_series_approximation) [IsDomain (R ⧸ project_onto_lie_g p R)] {t : Fin m → R} {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i)
    (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ project_onto_lie_g p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) : truncation_cone_approximation p x := fun r c => by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := U.etale_and_subring
  haveI : Fact p.Prime := ⟨w.1⟩
  haveI := w.2.2.1
  have ker : RingHom.ker (MvPolynomial.map (σ := Fin m) (mk (project_onto_lie_g p W))) = project_onto_lie_g p (MvPolynomial (Fin m) W) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  haveI : (project_onto_lie_g p (MvPolynomial (Fin m) W)).IsPrime := ker ▸ RingHom.ker_isPrime _
  haveI := CharP.quotient W p fun u => w.2.2.1.ne_top (Ideal.span_singleton_eq_top.2 u)
  haveI := RingHom.ker_isPrime (mod_p_map (p := p) x)
  refine mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((etale_prime_ideal_trivial f1 (Q := RingHom.ker (mod_p_map x)) fun a u => ?_).le
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 c) : mod_p_map x (mk _ r) = 0)))
  obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective a
  have e : ((mod_p_map x).comp f).comp (MvPolynomial.map (Int.castRingHom _)) = (g.comp (mk _)).comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [g2, f2, k]
  have := ker.ge (Ideal.Quotient.eq_zero_iff_mem.1 ((injective_iff_map_eq_zero g).1 (etale_implies_injective_etale_adic_lifting g1) _
    ((DFunLike.congr_fun e a).symm.trans u)))
  rw [RingHom.mem_ker, MvPolynomial.map_map, Subsingleton.elim ((mk (project_onto_lie_g p W)).comp _)
    ((ZMod.castHom dvd_rfl (W ⧸ project_onto_lie_g p W)).comp (Int.castRingHom _)), ← MvPolynomial.map_map] at this
  rw [(injective_iff_map_eq_zero _).1 (MvPolynomial.map_injective _ (RingHom.injective _)) _ this]
  exact zero_mem _
theorem complement_mul_mu (ex : etale_mod_p_lifting) (el : formal_etale_algebraic_uniqueness) {π} (a : parabolic_automorphism_structure U V π) (s : truncation_cone_approximation p π) (C : Subring R) (c : C.subtype.Etale) (y : R →+* V.S ⧸ project_onto_lie_g p V.S)
    (h : ∀ r ∈ C, ∃ u, y r = mk _ (π u)) : ∃ (T : presentation_data_pade_approximation_main p W m) (τ : U.S →+* T.S) (l : T.S →+* V.S), parabolic_automorphism_structure U T τ ∧ l.comp τ = π ∧
      (∀ r, ∃ v, y r = mk _ (l v)) ∧ ∀ Z : Subring (V.S ⧸ project_onto_lie_g p V.S), (∀ u, mk _ (π u) ∈ Z) → (∀ r, y r ∈ Z) → ∀ v, mk _ (l v) ∈ Z := by
  obtain ⟨χ, hχ⟩ := bounded_factorial_instance s (y.comp C.subtype) fun r => h r.1 r.2
  letI := χ.toAlgebra
  letI := (y.comp C.subtype).toAlgebra
  haveI : Algebra.Etale C R := c
  have etale_and_subring : (algebraMap (U.S ⧸ project_onto_lie_g p U.S) ((U.S ⧸ project_onto_lie_g p U.S) ⊗[C] R)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨B, _, i, q, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := ex p U.S _ _ U.pad.1 etale_and_subring
  let M := Algebra.TensorProduct.productMap (R := C) ⟨mod_p_map π, DFunLike.congr_fun hχ⟩ ⟨y, fun _ => rfl⟩
  have hM : ∀ u r, M (u ⊗ₜ r) = mod_p_map π u * y r := fun _ _ => rfl
  obtain ⟨l, ⟨l1, choice_q_H_pi_bound⟩, -⟩ := el p U.S B V.S i w.1 bound_iterated (etale_lifting_mod_p etale_and_subring k_leq_R_bound card_le_two_pow_T block_matrix_assembly) _ V.pad.2 (Ideal.mem_span_singleton_self _) π
    (M.toRingHom.comp q) (by
      rw [RingHom.comp_assoc, block_matrix_assembly]
      exact RingHom.ext fun u => (hM (mk _ u) 1).trans (by rw [map_one, mul_one]; rfl))
  have m_divisible_by_three : ∀ v, mk _ (l v) = M (q v) := DFunLike.congr_fun l1
  refine ⟨U.up i bound_iterated (etale_lifting_mod_p etale_and_subring k_leq_R_bound card_le_two_pow_T block_matrix_assembly), i, l, ⟨rfl, fun _ => rfl⟩, choice_q_H_pi_bound, fun r => (k_leq_R_bound (1 ⊗ₜ r)).imp fun v e =>
    ((m_divisible_by_three v).trans (by rw [e, hM, map_one, one_mul])).symm, fun Z integer_matrix_one total_scale v => (congrArg (· ∈ Z) (m_divisible_by_three v)).mpr ?_⟩
  generalize q v = t
  induction t with
  | tmul u r => obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u; exact mul_mem (integer_matrix_one u) (total_scale r)
  | add u v a b => rw [map_add]; exact add_mem a b
omit w
theorem etale_eval2_hom_property {t : Fin m → R} (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ project_onto_lie_g p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) :
    induces_etale_map_mod_p p (MvPolynomial.eval₂Hom (Int.castRingHom R) t) := by
  obtain ⟨f, f1, f2⟩ := h
  let ε := (Ideal.quotEquivOfEq (show project_onto_lie_g p (MvPolynomial (Fin m) ℤ) = RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p))) by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast])).trans
    (RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective _ ZMod.intCast_surjective))
  exact ⟨f.comp ε.toRingHom, RingHom.Etale.respectsIso.2 f ε f1, MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
    show f (MvPolynomial.map (Int.castRingHom (ZMod p)) (.X i)) = mk _ (MvPolynomial.eval₂Hom _ t (.X i))
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', f2]⟩

variable {n l m' : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {R' : Type} [CommRing R'] {θ : A →+* B} {g : sq_matrix n A}
theorem relation_transfer_along_injective_map {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} (i : Function.Injective θ) {d : jacobian_criterion_structure A} {d' : jacobian_criterion_structure B} (k : ∀ f, d' (θ f) = θ (d f)) {x y}
    (h : derivation_compatibility_condition_p_adic_valuation_galois_2 H a b d' (θ.comp x) (θ.comp y) (g.map θ)) : derivation_compatibility_condition_p_adic_valuation_galois_2 H a b d x y g := Matrix.map_injective i (by
  have s : ∀ {m : ℕ} (c : Fin m → A) (v : Fin m → vec_2 n A), θ ∘ (∑ j, c j • v j) = ∑ j, θ (c j) • θ ∘ v j := fun c v =>
    funext fun r => by simp
  simp only [derivation_compatibility_condition_p_adic_valuation_galois_2, RingHom.comp_apply, k] at h
  simp only [Matrix.map_add _ (map_add θ), Matrix.map_mul, ← map_ad_map, s]
  rwa [show (g.map d).map θ = (g.map θ).map d' from Matrix.ext fun _ _ => (k _).symm])
theorem unit_norm_lift (G : filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights H μ A) (i : Function.Injective θ) (h : is_good_transform H.L (g.map θ)) : is_good_transform H.L g :=
  ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (x := (gᵀ * transpose_relation H.L A).det) (by
    rw [← det_mul, show gᵀ * transpose_relation H.L A * g = transpose_relation H.L A from Matrix.map_injective i (by
      simp only [Matrix.map_mul, ring_hom_map_identity_matrix, transpose_map]; exact L.parabolic_automorphism_structure.transpose_relation h.2 (mul_nonsing_inv _ (is_unit_det_of_is_unit h.1)))]
    exact G.k)), fun x => Matrix.map_injective i (by simp only [Matrix.map_mul, ← map_ad_map, ← phi_mul_vec_compat]; exact h.2 _)⟩

end almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
