import Mathlib.Order.Filter.FilterProduct
import Proofs.affine_spec_factorization
import Proofs.proper_group_torsion_fixed
import Proofs.padic_norm_triangle

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

open Filter Algebra.TensorProduct
open scoped TensorProduct

def eventually_for_all_large_m (Φ : ∀ (p : ℕ) [Fact p.Prime], (alg_closure_Q →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (alg_closure_Q →+* PadicAlgCl p) → Prop}

theorem eventually_for_all_large_m.mono (h : eventually_for_all_large_m Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) :
    eventually_for_all_large_m Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem eventually_for_all_large_m.and_2_x (h : eventually_for_all_large_m Φ) (k : eventually_for_all_large_m Ψ) :
    eventually_for_all_large_m fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem eventually_for_all_large_m.ramsey_of_always (k : ∀ p [Fact p.Prime] e, Ψ p e) : eventually_for_all_large_m Ψ :=
  Filter.Eventually.of_forall fun _ p _ _ e => k p e

theorem eventually_for_all_large_m.finite_and {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime],
    (alg_closure_Q →+* PadicAlgCl p) → Prop}
    (h : ∀ j, eventually_for_all_large_m (Φ j)) : eventually_for_all_large_m fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M]

theorem integral_element_norm_bound_affine_approximation_torsion_lifts (z : M) :
    eventually_for_all_large_m fun _ _ e => ‖e (algebraMap M alg_closure_Q z)‖ ≤ 1 :=
  (eventually_integral_embedding z).mono fun _ h p _ hp e =>
    h p hp (e.comp (algebraMap M alg_closure_Q))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure approx_congruence_affine_approximation_torsion_lifts {p : ℕ} [Fact p.Prime] (e : alg_closure_Q →+* PadicAlgCl p) (r : ℝ)
    (w w' : R →ₐ[M] alg_closure_Q) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : alg_closure_Q →+* PadicAlgCl p} {r : ℝ}
    {w w' w'' : R →ₐ[M] alg_closure_Q}

omit [NumberField M] in
theorem approx_congruence_affine_approximation_torsion_lifts.symm (h : approx_congruence_affine_approximation_torsion_lifts x e r w w') : approx_congruence_affine_approximation_torsion_lifts x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem approx_congruence_affine_approximation_torsion_lifts.trans (h : approx_congruence_affine_approximation_torsion_lifts x e r w w')
    (k : approx_congruence_affine_approximation_torsion_lifts x e r w' w'') : approx_congruence_affine_approximation_torsion_lifts x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem approx_congruence_affine_approximation_torsion_lifts.id_2 (h : approx_congruence_affine_approximation_torsion_lifts x e r w w') (hr : 0 ≤ r) :
    approx_congruence_affine_approximation_torsion_lifts x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem norm_mul_bound_affine_approximation_torsion_lifts {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) :
    ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_mul_difference_bound {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1)
    (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle (by simpa using norm_mul_bound_affine_approximation_torsion_lifts h1 h4) (by
    simpa using norm_mul_bound_affine_approximation_torsion_lifts h3 h2)

end

theorem approx_congruence_generator_extension (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) :
    eventually_for_all_large_m fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] alg_closure_Q, approx_congruence_affine_approximation_torsion_lifts x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .ramsey_of_always fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (integral_element_norm_bound_affine_approximation_torsion_lifts c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.and_2_x hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.and_2_x hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using norm_mul_bound_affine_approximation_torsion_lifts (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      norm_mul_difference_bound (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem tensor_product_approx_congruence (hx : Algebra.adjoin M (Set.range x) = ⊤)
    (s : R ⊗[M] R) : eventually_for_all_large_m fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] alg_closure_Q, approx_congruence_affine_approximation_torsion_lifts x e r u u' →
      approx_congruence_affine_approximation_torsion_lifts x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .ramsey_of_always fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((approx_congruence_generator_extension x hx a).and_2_x
      (approx_congruence_generator_extension x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using norm_mul_bound_affine_approximation_torsion_lifts (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      norm_mul_difference_bound (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert norm_mul_bound_affine_approximation_torsion_lifts (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.and_2_x hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle a1 exponential_size_bound, ?_, ?_⟩
    · convert valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle a2 product_le_exponential using 2
      ring
    · convert valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle a3 card_le_two_pow_threshold using 2
      ring

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum M} (C : affine_chart_data_affine_approximation_torsion_lifts A.X.hom)

def lifts_to_algebra_hom (P : A.injective_nonzero_galois_stable (algebraMap M alg_closure_Q)) (w : C.R →ₐ[M] alg_closure_Q) : Prop :=
  P.left = affine_spec_map (w : C.R →+* alg_closure_Q) ≫ C.ι

variable {C} {P P' : A.injective_nonzero_galois_stable (algebraMap M alg_closure_Q)} {w w' : C.R →ₐ[M] alg_closure_Q}

theorem lift_exists_from_ring_hom {z : C.R →+* alg_closure_Q} (h : P.left = affine_spec_map z ≫ C.ι) :
    ∃ w, lifts_to_algebra_hom C P w ∧ ∀ a, w a = z a := by
  have h1 : affine_spec_map (z.comp (algebraMap M C.R)) = affine_spec_map (algebraMap M alg_closure_Q) := by
    rw [affine_spec_map_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (affine_spec_map_injective h1)⟩, h, fun _ => rfl⟩

theorem lifts_to_algebra_hom.unique_2 (h : lifts_to_algebra_hom C P w) (h' : lifts_to_algebra_hom C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (affine_spec_map_cancel C.ι (h.symm.trans h'))

theorem lifts_to_algebra_hom.lift_determines_point (h : lifts_to_algebra_hom C P w) (h' : lifts_to_algebra_hom C P' w') (e : ∀ l,
    w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem lifts_to_algebra_hom.lift_transport_under_iso (h : lifts_to_algebra_hom C P w)
    (ψ : fixing_subgroup_galois_automorphisms_alg_closure (Set.range (algebraMap M alg_closure_Q))) :
    ∃ w', lifts_to_algebra_hom C (torsion_action_by_automorphism A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  lift_exists_from_ring_hom (P := torsion_action_by_automorphism A ψ P) (z := (ψ.1 : alg_closure_Q →+* alg_closure_Q).comp
    (w : C.R →+* alg_closure_Q)) (by
    rw [affine_spec_map_comp, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem factor_through_some_chart {J : Type} (C : J → affine_chart_data_affine_approximation_torsion_lifts A.X.hom) (h : ∀ y, ∃ j,
    y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = affine_spec_map ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, affine_spec_local_factorization (C j).ι _ hj⟩

theorem division_approximation_on_chart (C C₀ : affine_chart_data_affine_approximation_torsion_lifts A.X.hom) {ε : C₀.R →+* M}
    (hε : η[A.X].left = affine_spec_map ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] alg_closure_Q, productMap w w f = 1) ∧ ∀ P P' w w', lifts_to_algebra_hom C P w →
        lifts_to_algebra_hom C P' w' →
        productMap w w' f ≠ 0 → ∃ u, lifts_to_algebra_hom C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (affine_spec_map (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (affine_spec_map φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← affine_spec_map_comp]
      exact congrArg affine_spec_map φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (affine_spec_map (algebraMap M T)) ⟶ Over.mk (affine_spec_map (algebraMap M S))) := fun φ =>
    Over.homMk (affine_spec_map φ.toRingHom) ((affine_spec_map_comp _ _).symm.trans
      (congrArg affine_spec_map φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      affine_spec_map φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (affine_spec_map_comp ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := open_set_preimage_element (T := C.R) («μ» :=
    (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := affine_spec_localized_factorization C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 alg_closure_Q (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, reduction_coordinate_height_dichotomy, h7⟩ := lift_exists_from_ring_hom h4
    exact ⟨u, reduction_coordinate_height_dichotomy, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem affine_ring_hom_extension {C₀ : affine_chart_data_affine_approximation_torsion_lifts A.X.hom} {ε : C₀.R →+* M}
    (hε : η[A.X].left = affine_spec_map ε ≫ C₀.ι) :
    ∃ o, lifts_to_algebra_hom C₀ 1 o ∧ ∀ a, o a = algebraMap M alg_closure_Q (ε a) :=
  lift_exists_from_ring_hom (P := 1) (C := C₀) (z := (algebraMap M alg_closure_Q).comp ε) (by
    rw [affine_spec_map_comp, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem affine_cover_norm_bound {J : Type} [Finite J] (C : J → affine_chart_data_affine_approximation_torsion_lifts A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
      eventually_for_all_large_m fun _ _ e => ∀ P : A.injective_nonzero_galois_stable (algebraMap M alg_closure_Q),
      ∃ j w, lifts_to_algebra_hom (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [eventually_for_all_large_m, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint alg_closure_Q))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
      (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] alg_closure_Q, i n = i₀ → lifts_to_algebra_hom (C i₀) (P n) w :=
    fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := affine_spec_local_factorization (C i₀).ι (P n).left (k ▸ hi n)
      exact (lift_exists_from_ring_hom hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := affine_spec_local_factorization (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (lift_exists_from_ring_hom hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) alg_closure_Q :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* alg_closure_Q))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → alg_closure_Q) : Germ _ alg_closure_Q) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) alg_closure_Q) :=
    { carrier := {y | ∃ v : ℕ → alg_closure_Q, (v : Germ _ alg_closure_Q) = y ∧ ∀ᶠ n in hyperfilter ℕ,
      ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using norm_mul_bound_affine_approximation_torsion_lifts k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by
          simpa using valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (integral_element_norm_bound_affine_approximation_torsion_lifts c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ :=
    valuation_ring_lifting_affine_approximation_torsion_lifts A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (affine_spec_map z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← affine_spec_map_comp]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, frame_derivative_formula⟩ := affine_spec_local_factorization (C j).ι Q hj
  rw [frame_derivative_formula, ← Category.assoc, ← affine_spec_map_comp] at hQ
  obtain ⟨f, h3, h4⟩ := basic_open_cover
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := affine_spec_localized_factorization (C j).ι (C i₀).ι f h4
  have reduction_coordinate_height_dichotomy : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, z_sub_x_ne_zero⟩ := h5 _ z reduction_coordinate_height_dichotomy
  obtain rfl := affine_spec_map_cancel _ (hQ.symm.trans h7)
  choose y parameter_y_at_least_one y2 using fun l => (v ((C j).x l)).2
  have h_sub_ne_zero : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (parameter_y_at_least_one l)).trans (z_sub_x_ne_zero ((C j).x l)))
  have eval_sum_result_2 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => reduction_coordinate_height_dichotomy (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩, unit_shift_lemma, pair_four_eq_neg_2⟩ :=
    ((h0.and eval_sum_result_2).and ((eventually_all.2 h_sub_ne_zero).and (eventually_all.2 y2))).exists
  obtain ⟨u, pair_five_eq_inv, bounded_isotropic_set_cardinality⟩ := h5 alg_closure_Q (w n : (C i₀).R →+* alg_closure_Q) degree_formula_local_embedding_approximation
  obtain ⟨u', ackermann_7_realization, ackermann_8_realization⟩ := lift_exists_from_ring_hom ((hw n ceiling_quotient_formula).trans pair_five_eq_inv)
  refine hP n j u' ⟨ackermann_7_realization, fun l => ?_⟩
  rw [ackermann_8_realization, mul_right_cancel₀ (pow_ne_zero _ degree_formula_local_embedding_approximation) ((bounded_isotropic_set_cardinality _).trans (unit_shift_lemma l).symm)]
  exact pair_four_eq_neg_2 l

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {A : proper_integral_group_object_etale_derivations_galois_spectrum M} (C : affine_chart_data_affine_approximation_torsion_lifts A.X.hom)
    {C₀ : affine_chart_data_affine_approximation_torsion_lifts A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = affine_spec_map ε ≫ C₀.ι) {o : C₀.R →ₐ[M] alg_closure_Q} (h1 : lifts_to_algebra_hom C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M alg_closure_Q (ε a))
include hε h2

theorem affine_quotient_approximation :
    ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, eventually_for_all_large_m fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', lifts_to_algebra_hom C P w → lifts_to_algebra_hom C P' w' → approx_congruence_affine_approximation_torsion_lifts C.x e r w w' → ∃ u,
      lifts_to_algebra_hom C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := division_approximation_on_chart C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((tensor_product_approx_congruence C.x C.gen f).and_2_x
      (eventually_for_all_large_m.finite_and fun l =>
      tensor_product_approx_congruence C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r poly_f r1 P P' w w' ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma => ?_⟩
  have h5 := (h.1 r poly_f _ _ _ _ (unit_shift_lemma.id_2 poly_f) unit_shift_lemma.symm).2.1
  obtain ⟨u, reduction_coordinate_height_dichotomy, h7⟩ := h4 P P' w w' ceiling_quotient_formula degree_formula_local_embedding_approximation fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, reduction_coordinate_height_dichotomy, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r poly_f _ _ _ _ (unit_shift_lemma.id_2 poly_f) unit_shift_lemma.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem affine_close_quotient_lift : eventually_for_all_large_m fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', lifts_to_algebra_hom C P w → lifts_to_algebra_hom C P' w' →
    approx_congruence_affine_approximation_torsion_lifts C.x e r w w' → ∃ u, lifts_to_algebra_hom C₀ (P / P') u ∧
      approx_congruence_affine_approximation_torsion_lifts C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := affine_quotient_approximation C hε h2
  refine (h3.and_2_x ((eventually_for_all_large_m.finite_and fun l =>
    tensor_product_approx_congruence C.x C.gen (H l)).and_2_x
    (eventually_for_all_large_m.finite_and fun l =>
      integral_element_norm_bound_affine_approximation_torsion_lifts (ε (C₀.x l))))).mono fun p _ e h r poly_f r1 P P' w w' ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma =>
        ?_
  obtain ⟨u, h4, h5⟩ := h.1 r poly_f r1 P P' w w' ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma
  obtain ⟨u', reduction_coordinate_height_dichotomy, h7⟩ := h.1 r poly_f r1 P P w w ceiling_quotient_formula ceiling_quotient_formula (unit_shift_lemma.id_2 poly_f)
  obtain rfl := h1.unique_2 (div_self' P ▸ reduction_coordinate_height_dichotomy)
  have z_sub_x_ne_zero : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have pair_four_eq_neg_2 := (h.2.1 l r poly_f _ _ _ _ (unit_shift_lemma.id_2 poly_f) unit_shift_lemma.symm).2.1
    have pair_five_eq_inv : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [valuation_subring_data_reduced_basis_valuation.norm_eq_of_strict_sub_bound (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, pair_five_eq_inv,
      _root_.mul_one] at pair_four_eq_neg_2
  have h_sub_ne_zero : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by
    simpa using valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle ((z_sub_x_ne_zero l).trans r1.le) (h_sub_ne_zero l), h_sub_ne_zero, z_sub_x_ne_zero⟩

omit C in
theorem affine_quotient_error_bound : eventually_for_all_large_m fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w' u, lifts_to_algebra_hom C₀ P w →
    lifts_to_algebra_hom C₀ P' w' → lifts_to_algebra_hom C₀ (P / P') u → approx_congruence_affine_approximation_torsion_lifts C₀.x e r w o →
      approx_congruence_affine_approximation_torsion_lifts C₀.x e r w' o →
    approx_congruence_affine_approximation_torsion_lifts C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := affine_quotient_approximation C₀ hε h2
  refine (h3.and_2_x (eventually_for_all_large_m.finite_and fun l =>
    tensor_product_approx_congruence C₀.x C₀.gen (H l))).mono
    fun p _ e h r poly_f r1 P P' w w' u ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv bounded_isotropic_set_cardinality l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r poly_f r1 P P' w w' ceiling_quotient_formula degree_formula_local_embedding_approximation (pair_four_eq_neg_2.trans pair_five_eq_inv.symm)
  obtain ⟨_, exponential_size_bound, product_le_exponential⟩ := h.1 r poly_f r1 P 1 w o ceiling_quotient_formula h1 pair_four_eq_neg_2
  obtain ⟨_, c1, c2⟩ := h.1 r poly_f r1 P' 1 w' o degree_formula_local_embedding_approximation h1 pair_five_eq_inv
  obtain ⟨_, d1, d2⟩ := h.1 r poly_f r1 P' P' w' w' degree_formula_local_embedding_approximation degree_formula_local_embedding_approximation (pair_five_eq_inv.id_2 poly_f)
  obtain rfl := unit_shift_lemma.unique_2 a1
  obtain rfl := ceiling_quotient_formula.unique_2 (div_one P ▸ exponential_size_bound)
  obtain rfl := degree_formula_local_embedding_approximation.unique_2 (div_one P' ▸ c1)
  obtain rfl := h1.unique_2 (div_self' P' ▸ d1)
  have s1 := (h.2 l r poly_f _ _ _ _ pair_four_eq_neg_2 pair_five_eq_inv).2.2
  have s2 := (h.2 l r poly_f _ _ _ _ pair_five_eq_inv pair_five_eq_inv).2.2
  convert valuation_subring_data_reduced_basis_valuation.norm_sub_nonstrict_triangle (valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle (valuation_subring_data_reduced_basis_valuation.norm_sub_nonstrict_triangle
    (valuation_subring_data_reduced_basis_valuation.norm_sub_nonstrict_triangle s1 s2) (norm_mul_bound_affine_approximation_torsion_lifts (bounded_isotropic_set_cardinality.sub l) (a2 l).1))
    (norm_mul_bound_affine_approximation_torsion_lifts (pair_four_eq_neg_2.sub l) (product_le_exponential l).1)) (norm_mul_bound_affine_approximation_torsion_lifts (pair_five_eq_inv.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (product_le_exponential l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem affine_torsion_triviality :
    eventually_for_all_large_m fun p _ e => ∀ Q u, lifts_to_algebra_hom C₀ Q u → ∀ r < 1,
    approx_congruence_affine_approximation_torsion_lifts C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((affine_close_quotient_lift C₀ hε h1 h2).and_2_x
    (affine_quotient_error_bound hε h1 h2)).mono
    fun p hp e h Q u ceiling_quotient_formula r₀ r1 degree_formula_local_embedding_approximation N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have poly_f : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (degree_formula_local_embedding_approximation.sub l).trans_lt r1
  have unit_shift_lemma : approx_congruence_affine_approximation_torsion_lifts C₀.x e r u o := ⟨degree_formula_local_embedding_approximation.left, degree_formula_local_embedding_approximation.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, lifts_to_algebra_hom C₀ (Q⁻¹ ^ n) v ∧ approx_congruence_affine_approximation_torsion_lifts C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, unit_shift_lemma.symm.id_2 poly_f, fun l => by simpa using mul_nonneg poly_f poly_f⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', exponential_size_bound, product_le_exponential⟩ := h.1 r poly_f r2 _ _ _ _ a1 ceiling_quotient_formula (a2.trans unit_shift_lemma.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], product_le_exponential, fun l => ?_⟩
      convert valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle (h.2 r poly_f r2 _ _ _ _ _ a1 ceiling_quotient_formula exponential_size_bound a2 unit_shift_lemma product_le_exponential l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.unique_2 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k =>
      hp.out.coprime_iff_not_dvd.1 hN.symm (padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg poly_f poly_f)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact ceiling_quotient_formula.lift_determines_point h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ unit_shift_lemma.sub l)))

omit C hε h1 h2 in
theorem uniform_torsion_invariance_affine_main : uniform_torsion_invariance := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := proper_cover_by_affine_charts A.X.hom
  obtain ⟨j₀, ε, hε⟩ := factor_through_some_chart C hC
  obtain ⟨o, h1, h2⟩ := affine_ring_hom_extension hε
  obtain ⟨m, hm⟩ :=
    ((affine_cover_norm_bound C hC).and_2_x ((eventually_for_all_large_m.finite_and fun j =>
    affine_close_quotient_lift (C j) hε h1 h2).and_2_x
    (affine_torsion_triviality hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := ceiling_quotient_formula P
  obtain ⟨w', exponential_size_bound, product_le_exponential⟩ := a1.lift_transport_under_iso ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [product_le_exponential] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := degree_formula_local_embedding_approximation j _ (norm_nonneg _) c2 _ _ _ _ exponential_size_bound a1
    ⟨fun l => by simpa using valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (equivalence_iff_action_fixes ⟨ψ, hψ⟩).2 (div_eq_one.1 (unit_shift_lemma _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

end
