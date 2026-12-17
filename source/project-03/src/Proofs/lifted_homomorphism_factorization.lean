import Proofs.over_morphism_relation
import Proofs.spec_morphism_factorization
import Proofs.approximation_spec_factorization

namespace galois_stabilizer_arithmetic.approximation_spec_factorization

open CategoryTheory AlgebraicGeometry MonObj Filter padic_norm_roots_of_unity Algebra.TensorProduct
open scoped TensorProduct
variable {M : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic M} (C : reduction_problem_data A.X.hom)

def homogeneous_eval_membership_relation (P : A.family_of_points (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic)) (w : C.R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  P.left = to_subspace_family (w : C.R →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ C.ι

variable {C} {P P' : A.family_of_points (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic)} {w w' : C.R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem exists_lifted_homomorphism {z : C.R →+* algebraic_closure_Q_galois_stabilizer_arithmetic} (h : P.left = to_subspace_family z ≫ C.ι) :
    ∃ w, homogeneous_eval_membership_relation C P w ∧ ∀ a, w a = z a := by
  have h1 : to_subspace_family (z.comp (algebraMap M C.R)) = to_subspace_family (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic) := by
    rw [spec_map_of_ring_hom_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (spec_map_injective_approximation_spec_factorization h1)⟩, h, fun _ => rfl⟩

theorem homogeneous_eval_membership_relation.unique_2 (h : homogeneous_eval_membership_relation C P w) (h' : homogeneous_eval_membership_relation C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (spec_map_cancel_right C.ι (h.symm.trans h'))

theorem homogeneous_eval_membership_relation.eq (h : homogeneous_eval_membership_relation C P w) (h' : homogeneous_eval_membership_relation C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem homogeneous_eval_membership_relation.base_tag_true (h : homogeneous_eval_membership_relation C P w) (ψ : stabilizer_of_fixed_point (Set.range (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))) :
    ∃ w', homogeneous_eval_membership_relation C (over_category_morphism_construction.base_tag_true A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  exists_lifted_homomorphism (P := over_category_morphism_construction.base_tag_true A ψ P) (z := (ψ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (w : C.R →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) (by
    rw [spec_map_of_ring_hom_comp, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem exists_factorization_through_cover {J : Type} (C : J → reduction_problem_data A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = to_subspace_family ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, spec_map_factorization_local_ring (C j).ι _ hj⟩

theorem product_map_division_property (C C₀ : reduction_problem_data A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = to_subspace_family ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic, productMap w w f = 1) ∧ ∀ P P' w w', homogeneous_eval_membership_relation C P w → homogeneous_eval_membership_relation C P' w' →
        productMap w w' f ≠ 0 → ∃ u, homogeneous_eval_membership_relation C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (to_subspace_family (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (to_subspace_family φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← spec_map_of_ring_hom_comp]
      exact congrArg to_subspace_family φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (to_subspace_family (algebraMap M T)) ⟶ Over.mk (to_subspace_family (algebraMap M S))) := fun φ =>
    Over.homMk (to_subspace_family φ.toRingHom) ((spec_map_of_ring_hom_comp _ _).symm.trans (congrArg to_subspace_family φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      to_subspace_family φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (spec_map_of_ring_hom_comp ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := basic_open_cover_via_surjection (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := adjoin_inverse_eval C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 algebraic_closure_Q_galois_stabilizer_arithmetic (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, reduction_coordinate_height_dichotomy, h7⟩ := exists_lifted_homomorphism h4
    exact ⟨u, reduction_coordinate_height_dichotomy, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem trivial_lifted_homomorphism {C₀ : reduction_problem_data A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = to_subspace_family ε ≫ C₀.ι) :
    ∃ o, homogeneous_eval_membership_relation C₀ 1 o ∧ ∀ a, o a = algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic (ε a) :=
  exists_lifted_homomorphism (P := 1) (C := C₀) (z := (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic).comp ε) (by
    rw [spec_map_of_ring_hom_comp, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem bounded_lifted_homomorphisms_on_cover {J : Type} [Finite J] (C : J → reduction_problem_data A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : eventually_all_primes fun _ _ e => ∀ P : A.family_of_points (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic),
      ∃ j w, homogeneous_eval_membership_relation (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [eventually_all_primes, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic, i n = i₀ → homogeneous_eval_membership_relation (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := spec_map_factorization_local_ring (C i₀).ι (P n).left (k ▸ hi n)
      exact (exists_lifted_homomorphism hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := spec_map_factorization_local_ring (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (exists_lifted_homomorphism hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) algebraic_closure_Q_galois_stabilizer_arithmetic :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* algebraic_closure_Q_galois_stabilizer_arithmetic))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic) : Germ _ algebraic_closure_Q_galois_stabilizer_arithmetic) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) algebraic_closure_Q_galois_stabilizer_arithmetic) :=
    { carrier := {y | ∃ v : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic, (v : Germ _ algebraic_closure_Q_galois_stabilizer_arithmetic) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using norm_add_le_of_le_padic_norm_bounds_and_embeddings k.1 k.2⟩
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
    obtain ⟨b, hb⟩ := eventually_atTop.1 (integral_element_norm_le_one_approximation_spec_factorization c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := gen_sub_iterate A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (to_subspace_family z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← spec_map_of_ring_hom_comp]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, boolean_component_weight⟩ := spec_map_factorization_local_ring (C j).ι Q hj
  rw [boolean_component_weight, ← Category.assoc, ← spec_map_of_ring_hom_comp] at hQ
  obtain ⟨f, h3, h4⟩ := basic_open_witness
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := adjoin_inverse_eval (C j).ι (C i₀).ι f h4
  have reduction_coordinate_height_dichotomy : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, z_sub_x_ne_zero⟩ := h5 _ z reduction_coordinate_height_dichotomy
  obtain rfl := spec_map_cancel_right _ (hQ.symm.trans h7)
  choose y parameter_y_at_least_one y2 using fun l => (v ((C j).x l)).2
  have h_sub_ne_zero : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (parameter_y_at_least_one l)).trans (z_sub_x_ne_zero ((C j).x l)))
  have eval_sum_result : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => reduction_coordinate_height_dichotomy (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩, unit_shift_lemma, pair_four_eq_neg_2⟩ :=
    ((h0.and eval_sum_result).and ((eventually_all.2 h_sub_ne_zero).and (eventually_all.2 y2))).exists
  obtain ⟨u, pair_five_eq_inv, bounded_isotropic_set_cardinality⟩ := h5 algebraic_closure_Q_galois_stabilizer_arithmetic (w n : (C i₀).R →+* algebraic_closure_Q_galois_stabilizer_arithmetic) degree_formula_local_embedding_approximation
  obtain ⟨u', ackermann_7_realization, ackermann_8_realization⟩ := exists_lifted_homomorphism ((hw n ceiling_quotient_formula).trans pair_five_eq_inv)
  refine hP n j u' ⟨ackermann_7_realization, fun l => ?_⟩
  rw [ackermann_8_realization, mul_right_cancel₀ (pow_ne_zero _ degree_formula_local_embedding_approximation) ((bounded_isotropic_set_cardinality _).trans (unit_shift_lemma l).symm)]
  exact pair_four_eq_neg_2 l

end galois_stabilizer_arithmetic.approximation_spec_factorization
