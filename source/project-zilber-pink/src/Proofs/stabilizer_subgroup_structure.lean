import Proofs.galois_valuation_ring_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.dense_subfield_structure_def
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K] [IsGalois L K] {R : Set (transcendental_witness L)} {l : ℕ}

theorem group_hom_ext_on_dense {M : Type} [AddGroup M] {H : AddSubgroup M} {a b : M} (e : a = b) (m : b ∈ H) : a ∈ H := e ▸ m
variable (L) in
def period_domain_seminorm_axiom_bundle (w : transcendental_witness K) : Prop := ∀ g : Gal(K/L), real_span_lie g w = w → g = 1
theorem finsupp_of_tuple {w v : transcendental_witness K} (h : period_domain_seminorm_axiom_bundle L v) (e : bounded_of_succ L w = bounded_of_succ L v) : (∑ g : Gal(K/L), if real_span_lie g w = v then (1 : ℤ) else 0) = 1 := by
  obtain ⟨g, rfl⟩ := hensel_lemma_holds e.symm
  refine (Finset.sum_eq_single g⁻¹ (fun a _ n => if_neg fun z => n (eq_inv_of_mul_eq_one_right (h (g * a) z))) (by simp)).trans (if_pos ?_)
  exact congrArg (real_span_lie · v) (mul_inv_cancel g)
theorem period_domain_seminorm_axiom_bundle.unit_valuation_one_implies_isometry {w : transcendental_witness K} (h : period_domain_seminorm_axiom_bundle L w) : compatible_lift_data (algebraMap L K) w := (box_sum_over_finite_set (L := L) w).elim fun _ e => dense_subfield_structure_def.unit_valuation_one_implies_isometry ((e w rfl).trans (finsupp_of_tuple h rfl))
omit [NumberField L] [NumberField K] [IsGalois L K] in
theorem all [FiniteDimensional L K] {σ : Gal(K/L)} (s : ∀ g, g ∈ Subgroup.zpowers σ) {P : Gal(K/L) → Prop} (a : P 1)
    (b : ∀ g, P g → P (σ * g)) (g : Gal(K/L)) : P g := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (s g)
  induction n with
  | zero => exact a
  | succ n ih => exact (congrArg P (pow_succ' σ n)).mpr (b _ ih)

def theta_submodule (R S : Set (transcendental_witness L)) (Y T : AddSubgroup (isomorphism_data_affine_map_intertwining L)) : AddSubgroup (p_adic_valuation_bound_spectral_decomposition_core L) where
  carrier := {d | ∃ z ∈ Y, ∃ x ∈ T, ∀ v ∉ R, d v = prime_exponent_existence v z + if v ∈ S then 0 else prime_exponent_existence v x}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨z, a, x, b, e⟩ ⟨z', a', x', b', e'⟩ => ⟨z + z', add_mem a a', x + x', add_mem b b', fun v m => by
    rw [Finsupp.add_apply, e v m, e' v m, map_add, map_add]; split_ifs <;> ring⟩
  neg_mem' := fun ⟨z, a, x, b, e⟩ => ⟨-z, neg_mem a, -x, neg_mem b, fun v m => by
    rw [Finsupp.neg_apply, e v m, map_neg, map_neg]; split_ifs <;> ring⟩

theorem proper_subgroup_existence [IsTotallyComplex L] (p : l.Prime) (d : finrank L K = l) (f : R.Finite) (r : ∀ w : transcendental_witness K, bounded_of_succ L w ∉ R → compatible_lift_data (algebraMap L K) w) :
    ∃ (k : ℕ) (H : AddSubgroup (p_adic_valuation_bound_spectral_decomposition_core L)), (∀ z ∈ V R k, dvd_map z ∈ H) ∧ (∀ v, l • .single v 1 ∈ H) ∧ (∀ v ∈ R, .single v 1 ∈ H) ∧
      (∀ w : transcendental_witness K, period_domain_seminorm_axiom_bundle L w → .single (bounded_of_succ L w) 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have := Fact.mk p
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have cayley_transform_cayley_transform_exponential := isCyclic_of_prime_card c
  obtain ⟨σ, s⟩ := cayley_transform_cayley_transform_exponential.exists_generator
  obtain ⟨W, k, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := unit_avoidance_subset K f
  obtain ⟨A, a1, a2⟩ := principal_ideal_pair L
  obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := principal_ideal_pair K
  obtain ⟨S, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ : ∃ S : Set (transcendental_witness L), S.Finite ∧ R ⊆ S ∧ A ⊆ S ∧ B ⊆ bounded_of_succ L ⁻¹' S := ⟨R ∪ A ∪ bounded_of_succ L '' B,
    (f.union a1).union (bound_iterated.image _), fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), fun w m => .inr ⟨w, m, rfl⟩⟩
  have extend_scalars_submodule_theta_series_lie_algebra := preimage_finite_set_finite (algebraMap L K) s1
  let T : AddSubgroup (isomorphism_data_affine_map_intertwining L) := U Sᶜ ⊔ (trace_JAJA (K := K) L).range ⊔ (W ⊓ U (bounded_of_succ L ⁻¹' S)).comap (up K)
  let H := theta_submodule R S ((V (bounded_of_succ L ⁻¹' R) k).comap (up K)) T
  have n : ∀ (v : transcendental_witness K) (n : ℤ), (∀ w, bounded_of_succ L w = bounded_of_succ L v → (∑ g : Gal(K/L), if real_span_lie g w = v then 1 else 0) = n) →
      Finsupp.single (bounded_of_succ L v) n ∈ H := fun v n h => by
    obtain ⟨y, e⟩ := approximation_existence_galois_valuation_ring_structure extend_scalars_submodule_theta_series_lie_algebra (fun w => if bounded_of_succ L w ∈ R then 0 else Finsupp.single v 1 w) k
    obtain ⟨π, q⟩ := k_leq_R_bound (.single v 1)
    refine ⟨trace_JAJA L y, by rw [AddSubgroup.mem_comap, trace_of_norm_expansion]; exact sum_mem fun g _ => gal_preserves_valuation_set_V g fun w m => (e w (s2 m)).2 (if_pos m) w rfl, trace_JAJA L (π - y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩), fun t m => ?_⟩
    obtain ⟨w, rfl⟩ := valuation_ring_surjective (algebraMap L K) t
    have : Finsupp.single (bounded_of_succ L v) n (bounded_of_succ L w) = ∑ g : Gal(K/L), Finsupp.single v (1 : ℤ) (real_span_lie g w) := by
      by_cases z : bounded_of_succ L w = bounded_of_succ L v
      · rw [z, Finsupp.single_eq_same, ← h w z]
        exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
      · rw [Finsupp.single_eq_of_ne z]
        exact (Finset.sum_eq_zero fun g _ => Finsupp.single_eq_of_ne fun q : real_span_lie g w = v => z (q ▸ (norm_invariant_under_gal_action w g).symm)).symm
    rw [this, ← (r w m).2, ← (r w m).2]
    split_ifs with z
    · rw [add_zero, valuation_of_trace_expansion]
      exact Finset.sum_congr rfl fun g _ => ((e _ (show bounded_of_succ L (real_span_lie g w) ∈ S from (norm_invariant_under_gal_action w g).symm ▸ z)).1.trans
        (if_neg (by rwa [norm_invariant_under_gal_action]))).symm
    · rw [← map_add, ← map_add, ← map_add, add_sub_cancel, valuation_of_trace_expansion]
      exact Finset.sum_congr rfl fun g _ => (q _ fun t => z (Set.mem_of_eq_of_mem (norm_invariant_under_gal_action w g).symm (existence_bound_nat_param t))).symm
  have n1 := fun w (h : period_domain_seminorm_axiom_bundle L w) => n w 1 fun _ => finsupp_of_tuple h
  refine ⟨k, H, fun z m => ⟨z, unit_group_map_preserves_V _ m, 0, zero_mem _, fun v _ => by simp [divisor_map_apply]⟩, fun v => ?_, fun v m =>
    ⟨0, zero_mem _, 0, zero_mem _, fun t q => by simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem m q).symm]⟩, n1,
    not_forall.1 fun top => ?_⟩
  · obtain ⟨w, rfl⟩ := valuation_ring_surjective (algebraMap L K) v
    by_cases h : period_domain_seminorm_axiom_bundle L w
    · exact nsmul_mem (n1 w h) l
    obtain ⟨g, e⟩ := not_forall.1 h
    have x := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 e).2) (P := fun a => real_span_lie a w = w) (gal_action_identity_galois_valuation_ring_structure w)
      fun a q => by rw [gal_action_mul_composition_galois_valuation_ring_structure, (Classical.not_imp.1 e).1, q]
    rw [Finsupp.smul_single, nsmul_one]
    refine n w l fun t q => ?_
    obtain ⟨a, rfl⟩ := hensel_lemma_holds q.symm
    simp only [x, if_true, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, c]
  have top_level_sigma_equals_base : ∀ x, x ∈ T := fun x => by
    obtain ⟨z, a, y, b, e⟩ := gen (H := H) (d := (dvd_map x).filter (· ∉ S)) fun v _ => top v
    rw [show x = x - z - y + z + y by abel]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left fun v m => ?_))
      (AddSubgroup.mem_sup_right ⟨w_of_EE_identity a, fun w m => (em (bounded_of_succ L w ∈ R)).elim (V_le_U a w) fun q => (valuation_zero_iff_galois_valuation_ring_structure _ w z).2 ?_⟩)) b
    · have := e v fun q => m (s2 q)
      rw [Finsupp.filter_apply_pos (· ∉ S) _ m, if_neg (show v ∉ S from m), divisor_map_apply] at this
      rw [map_sub, map_sub, this]; ring
    · have := e _ q
      rwa [Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 m), if_pos (show bounded_of_succ L w ∈ S from m), add_zero, eq_comm] at this
  let ρ := t_pow_r_eq L K
  have fx : ∀ c : isomorphism_data_affine_map_intertwining L, (ρ σ - 1) (up K c) = 0 := fun c => sub_eq_zero.2 (unit_val_injective (σ.commutes _))
  have cyc : ∀ Y : AddSubgroup (isomorphism_data_affine_map_intertwining K), (∀ g : Gal(K/L), ∀ x ∈ Y, commutation_with g x ∈ Y) → ∀ x, commutation_with σ x - x ∈ Y → ∀ g : Gal(K/L), commutation_with g x - x ∈ Y :=
    fun Y a x b => all s (group_hom_ext_on_dense (sub_self x) (zero_mem Y)) fun g q => group_hom_ext_on_dense
      (by rw [map_sub, sub_add_sub_cancel]; rfl) (add_mem (a σ _ q) b)
  have combine_tori : ∀ (Y : Set (transcendental_witness L)) x, commutation_with σ x - x ∈ U (bounded_of_succ L ⁻¹' Y) → ∃ e : p_adic_valuation_bound_spectral_decomposition_core L, ∀ w, bounded_of_succ L w ∈ Y → bounded_of_succ L w ∉ R → prime_exponent_existence w x = e (bounded_of_succ L w) :=
    fun Y x a => ⟨(dvd_map (trace_JAJA L x)).mapRange (· / l) (Int.zero_ediv _), fun w m q => by
      rw [Finsupp.mapRange_apply, divisor_map_apply, ← (r w q).2, trace_of_norm_expansion, map_sum, Finset.sum_congr rfl fun g _ => sub_eq_zero.1
        ((map_sub _ _ _).symm.trans (cyc _ (fun g _ => gal_preserves_valuation_set_U g) x a g w m)), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, c, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 p.ne_zero)]⟩
  have nN : ∀ y, (∑ g, ρ g) y = up K (trace_JAJA L y) := fun y => (AddMonoidHom.finsetSum_apply _ _ _).trans (trace_of_norm_expansion y).symm
  have o := (orderOf_eq_card_of_forall_mem_zpowers s).trans c
  obtain ⟨e1, -, e2⟩ := unit_group_complement_rank extend_scalars_submodule_theta_series_lie_algebra
  have le : V (bounded_of_succ L ⁻¹' S) k ≤ W ⊓ U (bounded_of_succ L ⁻¹' S) := le_inf ((special_element_data (Set.preimage_mono s2) le_rfl).trans w_of_EE_identity) V_le_U
  have H1 : U (bounded_of_succ L ⁻¹' S)ᶜ ⊓ (∑ g, ρ g).ker ≤ (U (bounded_of_succ L ⁻¹' S)ᶜ).map (ρ σ - 1 : AddMonoid.End (isomorphism_data_affine_map_intertwining K)) := fun x m => by
      have double_poly_map : (∑ g, ρ g) (-x) = 0 := by rw [map_neg, show (∑ g, ρ g) x = 0 from (AddSubgroup.mem_inf.1 m).2, neg_zero]
      rw [nN] at double_poly_map
      obtain ⟨y, q⟩ := groupCohomology.exists_div_of_norm_eq_one s (x := u (-x)) ((algebraMap L K).injective
        ((congrArg u double_poly_map).trans (map_one (algebraMap L K)).symm))
      obtain ⟨y, q⟩ : ∃ y : isomorphism_data_affine_map_intertwining K, commutation_with σ y - y = x := ⟨.ofMul y, by
        rw [← neg_inj, neg_sub]; exact unit_val_injective ((unit_val_div (.ofMul y) (commutation_with σ (.ofMul y))).trans q)⟩
      obtain ⟨e, t⟩ := combine_tori Sᶜ y (group_hom_ext_on_dense q (AddSubgroup.mem_inf.1 m).1)
      obtain ⟨z, j⟩ := a2 e
      exact ⟨y - up K z, fun w v => by
        rw [map_sub, (r w fun i => v (s2 i)).2, j _ fun i => v (cancellation_mod_three i), t w v fun i => v (s2 i), sub_self],
        show (ρ σ - 1) (y - up K z) = x by rw [map_sub, fx, sub_zero]; exact q⟩
  have H2 : ∀ x, (ρ σ - 1) x ∈ W ⊓ U (bounded_of_succ L ⁻¹' S) → ∃ e ∈ U (bounded_of_succ L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker, ∃ y,
      x - e - (∑ g, ρ g) y ∈ W ⊓ U (bounded_of_succ L ⁻¹' S) := fun x m => by
      obtain ⟨z, q⟩ := W_cubed_zero x (cyc W w_of_WEx_identity x m.1)
      obtain ⟨e, t⟩ := combine_tori S x m.2
      obtain ⟨y, j⟩ := approximation_existence_galois_valuation_ring_structure s1 (fun v => if v ∈ R then 0 else e v - prime_exponent_existence v z) k
      have alg_hom_rename := unit_group_map_preserves_V (algebraMap L K) (show y ∈ V R k from fun v i => (j v (s2 i)).2 (if_pos i) v rfl)
      obtain ⟨_, i, z₃, iterate_three_eq_compose, i0⟩ := AddSubgroup.mem_sup.1 (top_level_sigma_equals_base (z + y))
      obtain ⟨z₁, i_two_ge_one, _, ⟨z₂, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 i
      refine ⟨up K z₁, ⟨fun w v => (valuation_zero_iff_galois_valuation_ring_structure _ w _).2 (i_two_ge_one _ v), fx z₁⟩, z₂, ?_⟩
      rw [nN, sub_sub, ← map_add, eq_sub_of_add_eq i0, map_sub, map_add,
        show x - (up K z + up K y - up K z₃) = up K z₃ - (up K z - x + up K y) by abel]
      refine sub_mem (AddSubgroup.mem_comap.1 iterate_three_eq_compose) ⟨W.add_mem q (w_of_EE_identity alg_hom_rename), fun w v => (em (bounded_of_succ L w ∈ R)).elim (W_Ex_zero_if_EE_eigen (add_mem q (w_of_EE_identity alg_hom_rename)) w) fun i => ?_⟩
      rw [map_add, map_sub, (r w i).2, (r w i).2, t w v i, (j _ v).1, if_neg i]
      ring
  have key : finrank ℤ ↥(U (bounded_of_succ L ⁻¹' S)ᶜ ⊓ (W ⊓ U (bounded_of_succ L ⁻¹' S))) ≤
      l * finrank ℤ ↥(U (bounded_of_succ L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker ⊓ (W ⊓ U (bounded_of_succ L ⁻¹' S))) := quadratic_form_prop_consequence p (D := ρ σ - 1) (N := ∑ g, ρ g) (E := U (bounded_of_succ L ⁻¹' S)ᶜ) (V := W ⊓ U (bounded_of_succ L ⁻¹' S)) (by
    rw [sub_add_cancel, ← IsCyclic.image_range_orderOf s, Finset.sum_image (by simpa using pow_injOn_Iio_orderOf), o]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _) (by
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => (map_mul ρ _ _).symm)
    (by rintro _ ⟨x, m, rfl⟩; exact AddSubgroup.sub_mem _ (gal_preserves_valuation_set_U (R := Sᶜ) σ m) m)
    (fun x m => AddSubgroup.mem_inf.2 ⟨sub_mem (w_of_WEx_identity σ x m.1) m.1, sub_mem (gal_preserves_valuation_set_U σ m.2) m.2⟩) H1 H2
    fun z => (e2 k).1 (Nat.eq_zero_of_zero_dvd (z ▸ AddSubgroup.index_dvd_of_le (sup_le_sup_left le _)))
  obtain ⟨u1, double_submodule_via_product⟩ := unit_group_finite_rank L
  obtain ⟨f1, f2⟩ := quotient_ker_map_first (H := U .univ) (up (L := L) K)
  have := (submodule_finite_rank_le (inf_le_left : U (bounded_of_succ L ⁻¹' S)ᶜ ⊓ (W ⊓ U (bounded_of_succ L ⁻¹' S)) ≤ _)).1
  have matrix_right_inverse := ((e2 k).2.ge.trans (submodule_finite_rank_le (inf_le_inf_left _ le)).2).trans (key.trans (Nat.mul_le_mul_left l ((submodule_finite_rank_le (K := (U .univ).map (up K))
    fun x m => by
      obtain ⟨z, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (u x)).2 fun g => congrArg u (sub_eq_zero.1
        (cyc ⊥ (fun g x q => (congrArg _ q).trans (map_zero _)) x m.1.2 g))
      obtain ⟨y, rfl⟩ : ∃ y : isomorphism_data_affine_map_intertwining L, up K y = x := ⟨mk z fun i => unit_val_ne_zero x (by rw [← q, i, map_zero]), unit_val_injective q⟩
      refine ⟨y, fun v _ => ?_, rfl⟩
      obtain ⟨w, rfl⟩ := valuation_ring_surjective (algebraMap L K) v
      exact (valuation_zero_iff_galois_valuation_ring_structure _ w _).1 ((em _).elim (m.2.2 w) (m.1.1 w))).2.trans (Nat.le.intro f2))))
  have matrix_left_inverse := (unit_group_finite_rank K).2 (isTotallyComplex_of_algebra L K)
  rw [← finrank_mul_finrank ℚ L K, d, ← double_submodule_via_product ‹_›] at matrix_left_inverse
  nlinarith [p.two_le]

omit [IsGalois L K]
variable (l) in
abbrev valuation_subring_data_valuation_subring_equivalence : AddSubgroup (isomorphism_data_affine_map_intertwining L) := (nsmulAddMonoidHom l).range
variable (l) in
def multiplicative_submultiplicative (a : isomorphism_data_affine_map_intertwining L) (v : transcendental_witness L) : Prop := ∃ c, smul_linear_map v (u (a - l • c) - 1) < smul_linear_map v l ^ l
theorem proper_subgroup_with_approximation [IsTotallyComplex L] (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) {a : isomorphism_data_affine_map_intertwining L} (n : a ∉ valuation_subring_data_valuation_subring_equivalence l) (f : R.Finite)
    (r : ∀ v ∉ R, multiplicative_submultiplicative l a v ∨ smul_linear_map v l = 1 ∧ prime_exponent_existence v a = 0) : ∃ (k : ℕ) (H : AddSubgroup (p_adic_valuation_bound_spectral_decomposition_core L)), V R k ⊔ valuation_subring_data_valuation_subring_equivalence l ≤ H.comap dvd_map ∧
      (∀ d, l • d ∈ H) ∧ (∀ v, v ∈ R ∨ multiplicative_submultiplicative l a v → .single v 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have n' : ∀ b, b ^ l ≠ u a := fun b e => n ⟨mk b fun i => unit_val_ne_zero a (by rw [← e, i, zero_pow p.ne_zero]), unit_val_injective ((unit_val_nsmul _ _).trans e)⟩
  have i := X_pow_sub_C_irreducible_of_prime p n'
  have z' : (primitiveRoots l L).Nonempty := ⟨ζ, (mem_primitiveRoots p.pos).2 z⟩
  have := Fact.mk p
  obtain ⟨K, _, _, _, _, d, α, e⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (_ : IsGalois L K), finrank L K = l ∧
      ∃ α : K, α ^ l = algebraMap L K (u a) := ⟨(Polynomial.X ^ l - Polynomial.C (u a)).SplittingField, _, .of_module_finite L _, _,
    isGalois_of_isSplittingField_X_pow_sub_C z' i _, finrank_of_isSplittingField_X_pow_sub_C z' i _, _, rootOfSplitsXPowSubC_pow _ _⟩
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have α0 : α ≠ 0 := fun q => unit_val_ne_zero (up K a) (e.symm.trans (by rw [q, zero_pow p.ne_zero]))
  have η : ∀ g : Gal(K/L), (α / g α) ^ l = 1 ∧ (g ≠ 1 → α / g α ≠ 1) := fun g => ⟨by
    rw [div_pow, ← map_pow, e, g.commutes, div_self ((map_ne_zero _).2 (unit_val_ne_zero a))], fun q t => by
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) α).2 (all (fun _ => mem_zpowers_of_prime_card c q) rfl
      fun h j => (congrArg g j).trans (eq_of_div_eq_one t).symm)
    exact n' b ((algebraMap L K).injective ((map_pow _ _ _).trans e))⟩
  have sp : ∀ w : transcendental_witness K, multiplicative_submultiplicative l a (bounded_of_succ L w) → period_domain_seminorm_axiom_bundle L w := fun w ⟨b, q⟩ g t => by_contra fun j => by
    obtain ⟨m, m0, h, -⟩ := valuation_ramification_index_galois_valuation_ring_structure (algebraMap L K) w
    have q := pow_lt_pow_left₀ q zero_le' m0
    rw [← map_pow _ _ l, ← h, ← h, map_sub, map_one, unit_val_div, map_div₀, ← e, unit_val_nsmul, map_pow, ← div_pow, map_pow, map_natCast, map_pow] at q
    obtain ⟨i, -, x, -⟩ := scaling_factor_existence _ (z.map_of_injective (algebraMap L K).injective) p.pos q
    have e2_product_positive : ∀ y, smul_linear_map w (g y) = smul_linear_map w y := fun y => ((gal_action_preserves_valuation_property w g).1 y).trans (congrArg (smul_linear_map · y) t)
    have y := Valuation.map_sub_lt _ x ((e2_product_positive _).trans_lt x)
    rw [map_sub g, map_pow g, g.commutes, sub_sub_sub_cancel_right, show ∀ s : L, α / algebraMap L K s - g (α / algebraMap L K s) =
      (α / g α - 1) * g (α / algebraMap L K s) from fun s => by
        rw [map_div₀, g.commutes, sub_mul, one_mul, div_mul_div_cancel₀ ((map_ne_zero g).2 α0)], map_mul, e2_product_positive,
      root_of_unity_absval_one _ p.ne_zero (v_invariant_under_proj _ (q.trans_le (pow_le_one' (valuation_lt_one_iff_divisible _ l) l))), mul_one] at y
    exact y.not_ge (indicator_index _ p.ne_zero (η g).1 ((η g).2 j))
  obtain ⟨k, H, h1, h2, h3, h4, h5⟩ := proper_subgroup_existence p d f fun w m => (em (period_domain_seminorm_axiom_bundle L w)).elim period_domain_seminorm_axiom_bundle.unit_valuation_one_implies_isometry fun q => by
    obtain ⟨r1, r2⟩ := (r _ m).resolve_left fun j => q (sp w j)
    obtain ⟨g, t⟩ := not_forall.1 q
    have e2_product_positive : ∀ (h : Gal(K/L)) y, smul_linear_map w (h y) = smul_linear_map w y := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 t).2)
      (fun _ => rfl) fun h j y => (((gal_action_preserves_valuation_property w g).1 _).trans (congrArg (smul_linear_map · _) (Classical.not_imp.1 t).1)).trans (j y)
    have v1 := root_of_unity_absval_one (smul_linear_map w) p.ne_zero ((congrArg _ e).trans (exists_gamma_beta_factorization.1 ((valuation_zero_iff_galois_valuation_ring_structure _ w a).2 r2)))
    obtain ⟨π, o⟩ := approximation_existence_galois_valuation_ring_structure (Set.finite_singleton w) 1 0
    obtain ⟨j, o'⟩ : ∃ j, ¬ smul_linear_map w (algebraMap L K (Algebra.trace L K (u π / α ^ j))) < smul_linear_map w (u π) := not_forall.1 fun x => by
      have := (smul_linear_map w).map_sum_lt (s := Finset.range l) (f := fun j => algebraMap L K (Algebra.trace L K (u π / α ^ j)) * α ^ j)
        (valuation_of_nonzero_ne_zero (unit_val_ne_zero π)) fun j _ => by rw [map_mul, map_pow, v1, one_pow, mul_one]; exact x j
      simp only [trace_eq_sum_automorphisms, Finset.sum_mul, map_div₀, map_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow] at this
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun h _ y => by
        rw [← Finset.mul_sum, (mul_eq_zero.1 ((geom_sum_mul _ l).trans (sub_eq_zero.2 (η h).1))).resolve_right
          (sub_ne_zero.2 ((η h).2 y)), mul_zero]) (by simp)] at this
      obtain ⟨m, -, h, -⟩ := valuation_ramification_index_galois_valuation_ring_structure (algebraMap L K) w
      have := (congrArg _ (map_natCast _ l).symm).trans ((h l).trans ((congrArg (· ^ m) r1).trans (one_pow m)))
      simp_all
    have one_le_two_pow_nat := (not_lt.1 o').antisymm (by
      rw [trace_eq_sum_automorphisms]
      exact Valuation.map_sum_le _ fun h _ => by rw [e2_product_positive, map_div₀, map_pow, v1, one_pow, div_one])
    exact unit_valuation_one_implies_isometry (x := mk _ fun y => valuation_of_nonzero_ne_zero (unit_val_ne_zero π) (one_le_two_pow_nat.trans (by rw [y, map_zero, map_zero]))) (nonzero_points_card_eq.2 (one_le_two_pow_nat.symm.trans (nonzero_points_card_eq.1 (o w rfl).1)))
  have reduction_coordinate_height_dichotomy := fun d => gen (H := H.comap (nsmulAddMonoidHom l)) (d := d) fun v _ => h2 v
  refine ⟨k, H, sup_le h1 (by rintro _ ⟨x, rfl⟩; exact group_hom_ext_on_dense (H := H) (map_nsmul dvd_map l x) (reduction_coordinate_height_dichotomy _)), reduction_coordinate_height_dichotomy,
    fun v q => q.elim (h3 v) fun q => ?_, h5⟩
  obtain ⟨w, rfl⟩ := valuation_ring_surjective (algebraMap L K) v
  exact h4 w (sp w q)

end almost_complex_lattice_automorphic.dense_subfield_structure_def
