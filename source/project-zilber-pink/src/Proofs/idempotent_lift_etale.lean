import Proofs.etale_ring_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.R
open pade_approximation_main.E IsLocalRing Polynomial
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)

variable {p n : ℕ} {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
theorem divisibility_implies_zero_etale_ring_hom {α : Type} (h : IsHausdorff (I p B) B) (D : α → B) (s : ∀ r, ∃ w, D r = p * D w) (r : α) : D r = 0 := eq_zero_of_dvd_all_powers h pm fun k => by
  induction k generalizing r with
  | zero => simp
  | succ k ih => obtain ⟨w, e⟩ := s r; rw [e, pow_succ']; exact mul_dvd_mul_left _ (ih w)
theorem idempotent_lift_unit {q : ℕ} (d : p ∣ q) {a b : A} (ha : a ^ q = a) (hb : b ^ q = b) (r : A →+* B) (z : (p : B) = 0) (e : r a = r b) :
    ∃ G, G * (a - b) = 0 ∧ IsUnit (r G) := ⟨_ - 1, by rw [sub_mul, (Commute.all a b).geom_sum₂_mul q, ha, hb, one_mul, sub_self], by
  obtain ⟨k, rfl⟩ := d
  simp [e, geom_sum₂_self, z]⟩
theorem idempotent_injectivity_mod_p [IsDomain A] [Nontrivial B] {q : ℕ} (d : p ∣ q) {a b : A} (ha : a ^ q = a) (hb : b ^ q = b) (r : A →+* B) (z : (p : B) = 0)
    (e : r a = r b) : a = b :=
  let ⟨_, g, u⟩ := idempotent_lift_unit d ha hb r z e
  sub_eq_zero.1 ((mul_eq_zero.1 g).resolve_left fun o => u.ne_zero (o ▸ map_zero r))
theorem quotient_idempotent_injectivity (c : main_structure_valuation_subgroup_factorization p A) {q : ℕ} (d : p ∣ q) {a b : A} (ha : a ^ q = a) (hb : b ^ q = b) (e : mk (I p A) a = mk _ b) : a = b :=
  let ⟨_, g, u⟩ := idempotent_lift_unit d ha hb _ (zeta_eval_pair pm) e
  sub_eq_zero.1 ((lift_mul_invariance c u).mul_right_eq_zero.1 g)
theorem prime_ideal_maximal (hp : p.Prime) : (I p ℤ).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
theorem card_zmod_prime (hp : p.Prime) : Nat.card (ℤ ⧸ I p ℤ) = p := (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
theorem Z_make_monic {N : ℕ} (l : 1 < N) : (X ^ N - X : A[X]).Monic := monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast l))
theorem exists_field_hom_nonvanishing (hp : p.Prime) {t : Fin n → S} (h : frame_structure_pade_approximation_main p (ev t)) [IsDomain (S ⧸ I p S)] {r : S} (d : ¬ (p : S) ∣ r) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (y : S →+* k), y r ≠ 0 ∧ (p : k) = 0 := by
  have := prime_ideal_maximal hp
  let := Ideal.Quotient.field (I p ℤ)
  have := Nat.finite_of_card_ne_zero ((card_zmod_prime hp).trans_ne hp.ne_zero)
  have n : mk (I p S) r ∉ (⊥ : Ideal _) := mt mk_eq_zero_iff_dvd.1 d
  rw [← isJacobsonRing_iff.1 (amf_construction h).isJacobsonRing ⊥ Ideal.isRadical_bot, Ideal.jacobson, Ideal.mem_sInf] at n
  push Not at n
  obtain ⟨M, ⟨-, m⟩, n⟩ := n
  let := Ideal.Quotient.field M
  have f := RingHom.finite_iff_finiteType_of_isJacobsonRing.2 ((amf_construction h).comp_surjective (mk_surjective (I := M)))
  algebraize [(mk M).comp (truncated_composition_in_kernel p (Int.castRingHom S))]
  exact ⟨_, inferInstance, Module.finite_of_finite (ℤ ⧸ I p ℤ), (mk M).comp (mk _), mt eq_zero_iff_mem.1 n,
    by rw [← map_natCast (mk M), zeta_eval_pair pm, map_zero]⟩
theorem main_conclusion_under_induction (hp : p.Prime) {K : Type} [Field K] [Finite K] [IsDomain A] (z : (p : K) = 0) (u u' : K →+* A) : ∃ m, ∀ c, u' c = u c ^ p ^ m := by
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  let := ZMod.algebra K p
  let i := algebraMap A (FractionRing A)
  algebraize [i.comp u, (i.comp u).comp (algebraMap (ZMod p) K)]
  let v : K →ₐ[ZMod p] FractionRing A := ⟨i.comp u', DFunLike.congr_fun (RingHom.ext_zmod ((i.comp u').comp (algebraMap _ K)) _)⟩
  obtain ⟨m, e⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p K (v.restrictNormal' K)
  refine ⟨m, fun c => IsFractionRing.injective A (FractionRing A) ((v.restrictNormal_commutes K c).symm.trans ?_)⟩
  rw [Nat.card_zmod] at e
  rw [← map_pow, ← e]; rfl
theorem normal_basis_exists (hp : p.Prime) {t : Fin n → S} (h : frame_structure_pade_approximation_main p (ev t)) (c : subspace_data_structure p S) [IsDomain (S ⧸ I p S)] (C : Subring S)
    (c1 : ∀ r : S, p * r ∈ C → r ∈ C) (c2 : ∀ r ∈ C, ∃ f : ℤ[X], f.IsPrimitive ∧ (p : S) ∣ aeval r f)
    (abs_le_one_cases : ∀ q τ, p ∣ q → 1 < q → τ ^ q = τ → τ ∈ C) :
    (∀ (B : Type) [CommRing B] (g g' : C →+* B), IsHausdorff (I p B) B → (∀ q τ, p ∣ q → τ ^ q = τ → g τ = g' τ) → ∀ r, g r = g' r) ∧
    ∀ (L : Type) [CommRing L] [IsDomain L] (u u' : C →+* L), (p : L) = 0 → ∃ m, ∀ r, u' r = u r ^ p ^ m := by
  have := prime_ideal_maximal hp
  let := Ideal.Quotient.field (I p ℤ)
  have s : ∀ r : C, (p : S) ∣ r → (p : C) ∣ r := fun r ⟨w, e⟩ => ⟨⟨w, c1 w (e ▸ r.2)⟩, Subtype.ext e⟩
  have : IsDomain (C ⧸ I p C) := Function.Injective.isDomain (truncated_composition_in_kernel p C.subtype) ((injective_iff_map_eq_zero _).2 fun a e => by
    obtain ⟨a, rfl⟩ := mk_surjective a
    exact mk_eq_zero_iff_dvd.2 (s a (mk_eq_zero_iff_dvd.1 e)))
  let := (truncated_composition_in_kernel p (Int.castRingHom C)).toAlgebra
  have : Algebra.IsIntegral (ℤ ⧸ I p ℤ) (C ⧸ I p C) := ⟨fun a => IsAlgebraic.isIntegral (by
    obtain ⟨a, rfl⟩ := mk_surjective a
    obtain ⟨f, f1, f2⟩ := c2 a a.2
    refine ⟨f.map (mk _), fun z => (Nat.prime_iff_prime_int.1 hp).not_unit (f1 _ ((C_dvd_iff_dvd_coeff _ _).2 fun i =>
      mk_eq_zero_iff_dvd.1 ((coeff_map _ i).symm.trans (z ▸ coeff_zero i)))), ?_⟩
    rw [aeval_def, eval₂_map]
    exact (hom_eval₂ f (Int.castRingHom C) (mk _) a).symm.trans (mk_eq_zero_iff_dvd.2 (s _ (f2.trans (aeval_algHom_apply C.subtype.toIntAlgHom a f).dvd))))⟩
  let := (isField_of_isIntegral_of_isField' (S := C ⧸ I p C) (Field.toIsField (ℤ ⧸ I p ℤ))).toField
  have F : ∀ {L : Type} [CommRing L] (u : C →+* L), (p : L) = 0 → ∃ v : C ⧸ I p C →+* L, v.comp (mk _) = u := fun u z =>
    bounded_factorial_instance _ mk_surjective u fun r q => zero_dvd_iff.1 (z ▸ dvd_map u (mk_eq_zero_iff_dvd.1 q))
  obtain ⟨k, _, _, y, -, z⟩ := exists_field_hom_nonvanishing hp h (r := 1) (mt mk_eq_zero_iff_dvd.2 one_ne_zero)
  obtain ⟨v, -⟩ := F (y.comp C.subtype) z
  have := Finite.of_injective v v.injective
  refine ⟨fun B _ g g' b e r => sub_eq_zero.1 (divisibility_implies_zero_etale_ring_hom b (fun r => g r - g' r) (fun r => ?_) r), fun L _ _ u u' z => ?_⟩
  · cases nonempty_fintype (C ⧸ I p C)
    have := (CharP.charP_iff_prime_eq_zero hp).2 (zeta_eval_pair (pm (A := C)))
    have d : p ∣ Fintype.card (C ⧸ I p C) := (CharP.cast_eq_zero_iff _ p _).1 (FiniteField.cast_card_eq_zero _)
    have l := Fintype.one_lt_card (α := C ⧸ I p C)
    have := c.2
    obtain ⟨τ, a, b⟩ := HenselianRing.is_henselian (I := I p S) _ (Z_make_monic l) r
      (by simpa using mem_span_singleton_iff_dvd.2 (dvd_map C.subtype (mk_eq_mk_iff_dvd_sub.1 ((map_pow _ _ _).trans (FiniteField.pow_card (mk (I p C) r)))))) (by
        obtain ⟨k, e⟩ := d
        simp [e, derivative_X_pow, zeta_eval_pair (pm (A := S))])
    replace a : τ ^ Fintype.card (C ⧸ I p C) = τ := by simpa [sub_eq_zero] using a
    obtain ⟨w, b⟩ := s (r - ⟨τ, abs_le_one_cases _ τ d l a⟩) (dvd_sub_comm.1 (mem_span_singleton_iff_dvd.1 b))
    exact ⟨w, by rw [eq_add_of_sub_eq b]; simp [e _ ⟨τ, _⟩ d (Subtype.ext a), mul_sub]⟩
  obtain ⟨u, rfl⟩ := F u z
  obtain ⟨u', rfl⟩ := F u' z
  exact (main_conclusion_under_induction hp (zeta_eval_pair pm) u u').imp fun m e r => e _

def valuation_frobenius_approximation_2 : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ : ℂ ≃+* ℂ, ∀ a ∈ V, IsAlgebraic ℚ a →
  V.valuation (σ a - a ^ p) < 1
variable {V : ValuationSubring ℂ}
theorem residue_field_alg_closed_etale_ring_hom : IsAlgClosed (ResidueField V) := .of_exists_root _ fun f m i => by
  obtain ⟨g, rfl, d, m'⟩ := lifts_and_degree_eq_and_monic (map_surjective _ residue_surjective f) m
  obtain ⟨z, e⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g (d ▸ (degree_pos_of_irreducible i).ne')
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (⟨g, m', e⟩ : IsIntegral V z)
  rw [aeval_algebraMap_eq_zero_iff] at e
  exact ⟨residue V a, by rw [eval_map, eval₂_at_apply, show g.eval a = 0 from e, map_zero]⟩
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom {a : V} : residue V a = 0 ↔ V.valuation a < 1 := (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
theorem scaling_factor_existence {N : ℕ} (l : 1 < N) {c : ResidueField V} (e : c ^ N = c) : ∃ a : V, IsAlgebraic ℚ (a : ℂ) ∧ residue V a = c := by
  obtain ⟨c, rfl⟩ := residue_surjective c
  have : V.valuation (eval (c : ℂ) (X ^ N - X)) < 1 := by simpa using residue_zero_iff_valuation_lt_one_etale_ring_hom.1 (show residue V (c ^ N - c) = 0 by simp [e])
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Z_make_monic l), map_multiset_prod, Multiset.map_map] at this
  obtain ⟨a, a1, a2⟩ : ∃ a ∈ (X ^ N - X : ℂ[X]).roots, V.valuation (c - a) < 1 := by_contra fun q => this.not_ge
    (Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul) le_rfl (Multiset.forall_mem_map_iff.2 fun a m => not_lt.1 fun z => q ⟨a, m, z⟩))
  refine ⟨c - ⟨_, (V.valuation_le_one_iff _).1 a2.le⟩, ⟨X ^ N - X, (Z_make_monic l).ne_zero, by simpa using (mem_roots'.1 a1).2⟩, ?_⟩
  rw [map_sub, sub_eq_self]; exact residue_zero_iff_valuation_lt_one_etale_ring_hom.2 a2
theorem irrationality_coe_rat_to_real {x : R →+* V} {a : R} (h : IsAlgebraic ℤ a) : IsAlgebraic ℚ (x a : ℂ) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom (V.subtype.comp x).toIntAlgHom)
def period_domain_seminorm_axiom_bundle (V : ValuationSubring ℂ) (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a : V, IsAlgebraic ℚ (a : ℂ) → ∃ m : σ a ∈ V, residue V ⟨_, m⟩ = residue V a ^ q
theorem sigma_invariant (σ : ℂ ≃+* ℂ) {a : ℂ} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) := h.algHom σ.toRingHom.toRatAlgHom
theorem period_domain_seminorm_axiom_bundle.col_dot_symm {q : ℕ} {σ : ℂ ≃+* ℂ} (h : period_domain_seminorm_axiom_bundle V q σ) (z : q ≠ 0) : direct_sum_decomposition V σ := fun a i => ⟨fun m => by_contra fun n => by
  obtain ⟨c, d⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 (V.inv_mem_nonunits_iff.2 (.inr n))
  obtain ⟨b, e⟩ := h ⟨_, c⟩ i.inv
  rw [(residue_eq_zero_iff _).2 d, zero_pow z, residue_zero_iff_valuation_lt_one_etale_ring_hom, ← V.mem_nonunits_iff] at e
  simp only [map_inv₀, V.inv_mem_nonunits_iff, map_eq_zero] at e
  exact e.elim (fun z => n (z ▸ zero_mem V)) (· m), fun m => (h ⟨a, m⟩ i).1⟩

variable (hp : p.Prime) (boolean_component_weight : V.valuation p < 1)
include hp boolean_component_weight
theorem apply_group_element_at_index (ex : valuation_frobenius_approximation_2) (m : ℕ) : ∃ σ, period_domain_seminorm_axiom_bundle V (p ^ m) σ := by
  obtain ⟨σ, s⟩ := ex p V hp boolean_component_weight
  induction m with
  | zero => exact ⟨.refl _, fun a _ => ⟨a.2, by simp⟩⟩
  | succ m ih =>
    obtain ⟨τ, u⟩ := ih
    refine ⟨τ.trans σ, fun a i => ?_⟩
    obtain ⟨b, e⟩ := u a i
    have := s _ b (sigma_invariant τ i)
    refine ⟨by simpa using add_mem ((V.valuation_le_one_iff _).1 this.le) (pow_mem b p), ?_⟩
    rw [pow_succ, pow_mul, ← e, ← map_pow (residue V), ← sub_eq_zero, ← map_sub (residue V)]
    exact residue_zero_iff_valuation_lt_one_etale_ring_hom.2 this
omit hp in
theorem conditional_select : (p : ResidueField V) = 0 := map_natCast (residue V) p ▸ residue_zero_iff_valuation_lt_one_etale_ring_hom.2 boolean_component_weight
variable {t : Fin n → R} (g : fast_growing_structure p t)
include g
theorem space_nonempty {r : R} (d : ¬ (p : R) ∣ r) : ∃ x : R →+* V, IsUnit (x r) ∧ (∀ a, IsAlgebraic ℚ (x a : ℂ)) ∧
    ∃ N, 1 < N ∧ ∀ a, residue V (x a) ^ N = residue V (x a) := by
  obtain ⟨h, -, _⟩ := g
  obtain ⟨k, _, _, y, one_le_y_x, z⟩ := exists_field_hom_nonvanishing hp (etale_of_quotient_map h) d
  cases nonempty_fintype k
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  have := (CharP.charP_iff_prime_eq_zero hp).2 (conditional_select boolean_component_weight)
  let := ZMod.algebra k p
  let := ZMod.algebra (ResidueField V) p
  have := residue_field_alg_closed_etale_ring_hom (V := V)
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  let l := (IsAlgClosed.lift : k →ₐ[ZMod p] ResidueField V).toRingHom
  have e : ∀ c, l c ^ Fintype.card k = l c := fun c => by rw [← map_pow, FiniteField.pow_card]
  choose a a1 a2 using fun i => scaling_factor_existence Fintype.one_lt_card (e (y (t i)))
  obtain ⟨x, ⟨x1, c0_prime_bound⟩, -⟩ := etale_unique_lifting_to_valuation_subring h V (ev a) (l.comp y) (ring_hom_ext_on_generators (by simp [a2]))
  replace c0_prime_bound : ∀ a, residue V (x a) = l (y a) := DFunLike.congr_fun c0_prime_bound
  obtain ⟨w, -, w_of_WEx_identity⟩ := special_mu_set h (ev fun i => (⟨a i, mem_algebraicClosure_iff.2 (a1 i)⟩ : algebraic_closure_Q_in_C)) (RingHom.ker_isPrime (V.subtype.comp x)) (by
    rw [RingHom.comap_ker, RingHom.comp_assoc, x1, ← RingHom.ker_comp_of_injective _ (algebraMap algebraic_closure_Q_in_C ℂ).injective, comp_ev_commutes, comp_ev_commutes]; rfl)
  refine ⟨x, (residue_ne_zero_iff_isUnit _).1 (c0_prime_bound r ▸ (map_ne_zero l).2 one_le_y_x), fun s => ?_, _, Fintype.one_lt_card, fun s => c0_prime_bound s ▸ e _⟩
  obtain ⟨f, f1, f2⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ algebraic_closure_Q_in_C).2 (Algebra.IsAlgebraic.isAlgebraic (w s))
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨f, f1, (aeval_algHom_apply (V.subtype.comp x).toIntAlgHom s f).trans
    (w_of_WEx_identity.le ((aeval_algHom_apply w.toIntAlgHom s f).symm.trans f2))⟩
omit boolean_component_weight in
theorem ring_hom_extension_lemma {ι : R →+* S} (c : subspace_data_structure p S) (i : matroid_isomorphism p ι) : let C := (have := g.2.2; have := domain_quotient_transfer i; Subalgebra.algebraicClosure ℤ S).toSubring
    (∀ (B : Type) [CommRing B] (g g' : C →+* B), IsHausdorff (I p B) B → (∀ q τ, p ∣ q → τ ^ q = τ → g τ = g' τ) → ∀ r, g r = g' r) ∧
    ∀ (L : Type) [CommRing L] [IsDomain L] (u u' : C →+* L), (p : L) = 0 → ∃ m, ∀ r, u' r = u r ^ p ^ m := by
  have := g.2.2
  have := domain_quotient_transfer i
  obtain ⟨j, _, -⟩ := (exists_compl_x p n R t hp g).2 S ι (equiv_iff_matrix_eq.2 ⟨c, i⟩)
  have := g.2.1
  have : CharZero S := charZero_of_inj_zero fun q e => by_contra fun z => (nat_cast_is_regular g.1 (Nat.pos_of_ne_zero z)).ne_zero (j (by simp [e]))
  exact normal_basis_exists hp (comp_ev_commutes ι t ▸ (etale_of_quotient_map g.1).comp i.etale_and_subring) c _ (fun r => .of_mul c.1.mem_nonZeroDivisors (isAlgebraic_natCast p))
    (fun r ⟨f, a, b⟩ => ⟨_, f.isPrimitive_primPart, aeval_primPart_eq_zero a b ▸ dvd_zero _⟩)
    fun q τ _ l e => ⟨_, (Z_make_monic l).ne_zero, by simp [e]⟩
theorem galois_image_membership (ex : valuation_frobenius_approximation_2) (v : main_structure_valuation_subgroup_factorization p V) {ι : R →+* S} (c : subspace_data_structure p S) (i : matroid_isomorphism p ι) (x x' : S →+* V) :
    ∃ σ, direct_sum_decomposition V σ ∧ ∀ a, IsAlgebraic ℤ a → (x' a : ℂ) = σ (x a) := by
  obtain ⟨a, b⟩ := ring_hom_extension_lemma hp g c i
  obtain ⟨m, b⟩ := b _ (((residue V).comp x).comp (Subring.subtype _)) (((residue V).comp x').comp (Subring.subtype _)) (conditional_select boolean_component_weight)
  obtain ⟨σ, s⟩ := apply_group_element_at_index hp boolean_component_weight ex m
  exact ⟨σ, s.col_dot_symm (pow_ne_zero _ hp.ne_zero), fun r l => congrArg Subtype.val (a V (x'.comp (Subring.subtype _))
    (((σ.toRingHom.comp (V.subtype.comp x)).comp (Subring.subtype _)).codRestrict V fun r => (s _ (irrationality_coe_rat_to_real r.2)).1) v.toIsHausdorff
    (fun q τ d e => idempotent_injectivity_mod_p d (by rw [← map_pow, e]) (by rw [← map_pow, e]) (residue V) (conditional_select boolean_component_weight) ((b τ).trans (s _ (irrationality_coe_rat_to_real τ.2)).2.symm)) ⟨r, l⟩)⟩
omit hp boolean_component_weight g
theorem main_result_wrapper_etale_ring_hom (ex : valuation_frobenius_approximation_2) : valuation_extension_algebraic_uniqueness := fun p V n R _ t hp boolean_component_weight v g x => ⟨fun Q _ η r g' d => by
  obtain ⟨y, one_le_y_x, y2, -⟩ := space_nonempty hp boolean_component_weight g' d
  obtain ⟨S, _, ι, c, i⟩ := pade_approximation_main.E.exists_compl_x (nat_cast_is_regular g.1 hp.pos)
  obtain ⟨x, rfl, -⟩ := extend_2 c.1 i v pm x
  obtain ⟨z, b, -⟩ := extend_2 c.1 i v pm (y.comp η)
  obtain ⟨σ, s, e⟩ := galois_image_membership hp boolean_component_weight g ex v c i z x
  obtain ⟨w, u⟩ := one_le_y_x.exists_right_inv
  replace u : (y r : ℂ) * w = 1 := congrArg Subtype.val u
  exact ⟨(σ.toRingHom.comp (V.subtype.comp y)).codRestrict V fun a => (s _ (y2 a)).2 (y a).2, .of_mul_eq_one
    ⟨σ w, (s _ (eq_inv_of_mul_eq_one_right u ▸ (y2 r).inv)).2 w.2⟩ (Subtype.ext ((map_mul σ _ _).symm.trans (u ▸ map_one σ))),
    fun a => sigma_invariant σ (y2 a), fun a l => Subtype.ext ((e _ (l.algHom ι.toIntAlgHom)).trans (congrArg (σ ·.1) (DFunLike.congr_fun b a))).symm⟩,
  fun _ _ _ y y' c => galois_image_membership hp boolean_component_weight g ex v (equiv_iff_matrix_eq.1 c).1 (equiv_iff_matrix_eq.1 c).2 y y'⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.R
