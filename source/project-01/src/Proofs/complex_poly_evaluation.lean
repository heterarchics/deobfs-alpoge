module
public import Proofs.theta_function_analyticity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

namespace complex_poly_evaluation

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev poly_eval_complex (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) : (Fin g → ℂ) → ℂ :=
  twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev alg_hom_eval_complex (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem poly_eval_mul (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    poly_eval_complex i τ (P * Q) z = poly_eval_complex i τ P z * poly_eval_complex i τ Q z := by
  simp [poly_eval_complex, twisted_polynomial_eval, MvPolynomial.eval₂_mul]

theorem poly_eval_add (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    poly_eval_complex i τ (P + Q) z = poly_eval_complex i τ P z + poly_eval_complex i τ Q z := by
  simp [poly_eval_complex, twisted_polynomial_eval, MvPolynomial.eval₂_add]

theorem poly_eval_vanishes_on_ideal (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    poly_eval_complex i τ P z = 0 := by
  have hP : P ∈ extended_vanishing_ideal L i τ M := by
    rw [← show RingHom.ker ρ = extended_vanishing_ideal L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [poly_eval_complex, twisted_polynomial_eval, Equiv.refl_apply, one_mul]
  rw [show (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) from rfl, ← h2]
  simpa using h1

theorem poly_eval_differentiable
    (hθ : ∀ c, Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) : Differentiable ℂ (poly_eval_complex i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : poly_eval_complex i τ (MvPolynomial.C a : MvPolynomial (derivation_rank_kernel_structure g M) L) =
        fun _ => i a :=
      funext fun z => by simp [twisted_polynomial_eval]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : poly_eval_complex i τ (p + q) = fun z => poly_eval_complex i τ p z + poly_eval_complex i τ q z :=
      funext fun z => poly_eval_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : poly_eval_complex i τ (p * MvPolynomial.X c) =
        fun z => poly_eval_complex i τ p z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
      funext z
      rw [poly_eval_mul]
      simp [poly_eval_complex, twisted_polynomial_eval]
    rw [this]
    exact hp.mul (hθ c)

theorem field_element_as_fraction {hM : 0 < M} (k : intermediate_field_from_ratio hM ρ) :
    ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

structure torsion_valuation_setup (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) : Prop where
  cone : kernel_equals_evaluation_ideal L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c
  non_vanishing_cond : ∀ Q, Q ∉ extended_vanishing_ideal L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q ≠ 0

def cozero_open_filter (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, k_nonneg_2, ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 k_nonneg_2,
      Set.inter_subset_inter hs ht⟩

theorem cozero_filter_nhdr_eventually {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in cozero_open_filter g, p z) :
    ∀ᶠ z in cozero_open_filter g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem cozero_filter_ae {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in cozero_open_filter g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem poly_eval_nonzero_ae (hS : torsion_valuation_setup i τ ρ)
    {Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in cozero_open_filter g, poly_eval_complex i τ Q z ≠ 0 := by
  have hrel : Q ∉ extended_vanishing_ideal L i τ M := by
    rw [← show RingHom.ker ρ = extended_vanishing_ideal L i τ M from hS.cone]
    exact hQ
  have hae := hS.non_vanishing_cond Q hrel
  have heq : ∀ z, poly_eval_complex i τ Q z =
      MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q := fun z => by
    simp [poly_eval_complex, twisted_polynomial_eval]
  refine ⟨{z | poly_eval_complex i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (poly_eval_differentiable hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem rational_function_eval_eq (hS : torsion_valuation_setup i τ ρ) {k : F}
    {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in cozero_open_filter g, poly_eval_complex i τ Q z ≠ 0 ∧
      alg_hom_eval_complex i τ ρ k z = poly_eval_complex i τ P z / poly_eval_complex i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, alg_hom_eval_complex i τ ρ k z =
      poly_eval_complex i τ hex.choose.1 z / poly_eval_complex i τ hex.choose.2 z := by
    intro z
    simp only [alg_hom_eval_complex, twisted_rational_eval]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, poly_eval_complex i τ hex.choose.1 z * poly_eval_complex i τ Q z =
      poly_eval_complex i τ P z * poly_eval_complex i τ hex.choose.2 z := by
    intro z
    have h0 := poly_eval_vanishes_on_ideal hS.cone hρ z
    rw [← poly_eval_mul, ← poly_eval_mul]
    rw [← sub_eq_zero]
    simpa [poly_eval_complex, twisted_polynomial_eval, MvPolynomial.eval₂_sub] using h0
  filter_upwards [poly_eval_nonzero_ae hS hQ, poly_eval_nonzero_ae hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev field_elem_eval (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : intermediate_field_from_ratio hM ρ) : (Fin g → ℂ) → ℂ :=
  twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem poly_eval_neg (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    poly_eval_complex i τ (-P) z = -poly_eval_complex i τ P z := by
  simp [poly_eval_complex, twisted_polynomial_eval, MvPolynomial.eval₂_neg]

theorem poly_eval_const (l : L) (z : Fin g → ℂ) :
    poly_eval_complex i τ (MvPolynomial.C l : MvPolynomial (derivation_rank_kernel_structure g M) L) z = i l := by
  simp [poly_eval_complex, twisted_polynomial_eval]

theorem field_elem_eval_add (hS : torsion_valuation_setup i τ ρ) (a b : intermediate_field_from_ratio hM ρ) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (a + b) z = field_elem_eval i τ a z + field_elem_eval i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := field_element_as_fraction a
  obtain ⟨P', Q', hQ', hb⟩ := field_element_as_fraction b
  have h_transpose_mul_inv : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : intermediate_field_from_ratio hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [rational_function_eval_eq hS hQ ha, rational_function_eval_eq hS hQ' hb,
    rational_function_eval_eq hS h_transpose_mul_inv hab] with z h1 h2 h3
  change alg_hom_eval_complex i τ ρ _ z = alg_hom_eval_complex i τ ρ _ z + alg_hom_eval_complex i τ ρ _ z
  rw [h1.2, h2.2, h3.2, poly_eval_add, poly_eval_mul, poly_eval_mul, poly_eval_mul]
  have := h1.1
  have := h2.1
  field_simp

theorem field_elem_eval_mul (hS : torsion_valuation_setup i τ ρ) (a b : intermediate_field_from_ratio hM ρ) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (a * b) z = field_elem_eval i τ a z * field_elem_eval i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := field_element_as_fraction a
  obtain ⟨P', Q', hQ', hb⟩ := field_element_as_fraction b
  have h_transpose_mul_inv : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : intermediate_field_from_ratio hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [rational_function_eval_eq hS hQ ha, rational_function_eval_eq hS hQ' hb,
    rational_function_eval_eq hS h_transpose_mul_inv hab] with z h1 h2 h3
  change alg_hom_eval_complex i τ ρ _ z = alg_hom_eval_complex i τ ρ _ z * alg_hom_eval_complex i τ ρ _ z
  rw [h1.2, h2.2, h3.2, poly_eval_mul, poly_eval_mul, mul_div_mul_comm]

theorem field_elem_eval_neg (hS : torsion_valuation_setup i τ ρ) (a : intermediate_field_from_ratio hM ρ) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (-a) z = -field_elem_eval i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := field_element_as_fraction a
  have hna : ((-a : intermediate_field_from_ratio hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [rational_function_eval_eq hS hQ ha, rational_function_eval_eq hS hQ hna] with z h1 h2
  change alg_hom_eval_complex i τ ρ _ z = -alg_hom_eval_complex i τ ρ _ z
  rw [h1.2, h2.2, poly_eval_neg, neg_div]

theorem field_elem_eval_inv (hS : torsion_valuation_setup i τ ρ) (a : intermediate_field_from_ratio hM ρ) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ a⁻¹ z = (field_elem_eval i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := field_element_as_fraction a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : intermediate_field_from_ratio    hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have eval_sum_result : ρ (1 : MvPolynomial (derivation_rank_kernel_structure g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [rational_function_eval_eq       hS eval_sum_result ha', rational_function_eval_eq hS eval_sum_result hia] with z h1 h2
    change alg_hom_eval_complex i τ ρ _ z =    (alg_hom_eval_complex i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [poly_eval_complex, twisted_polynomial_eval]
  · have hia : ((a⁻¹ : intermediate_field_from_ratio hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [rational_function_eval_eq hS hQ ha, rational_function_eval_eq hS hP hia] with z h1 h2
    change alg_hom_eval_complex i τ ρ _ z = (alg_hom_eval_complex i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem field_elem_eval_algebra_map (hS : torsion_valuation_setup i τ ρ) (l : L) :
    ∀ᶠ z in cozero_open_filter g,
      field_elem_eval i τ (algebraMap L (intermediate_field_from_ratio hM ρ) l) z = i l := by
  have eval_sum_result : ρ (1 : MvPolynomial (derivation_rank_kernel_structure g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (intermediate_field_from_ratio hM ρ) l : intermediate_field_from_ratio hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [rational_function_eval_eq hS eval_sum_result hl] with z h1
  change alg_hom_eval_complex i τ ρ _ z = _
  rw [h1.2, poly_eval_const]
  simp [poly_eval_complex, twisted_polynomial_eval]

theorem field_elem_eval_ne_zero (hS : torsion_valuation_setup i τ ρ) {a : intermediate_field_from_ratio hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := field_element_as_fraction a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [rational_function_eval_eq hS hQ hPQ, poly_eval_nonzero_ae hS hP] with z h1 h2
  change alg_hom_eval_complex i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem field_elem_eval_differentiable (hS : torsion_valuation_setup i τ ρ) (a : intermediate_field_from_ratio hM ρ) :
    ∀ᶠ z in cozero_open_filter g, DifferentiableAt ℂ (field_elem_eval i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := field_element_as_fraction a
  filter_upwards [cozero_filter_nhdr_eventually (rational_function_eval_eq hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => poly_eval_complex i τ P w * (poly_eval_complex i τ Q w)⁻¹) z :=
    ((poly_eval_differentiable hS.differentiable P) z).mul
      (((poly_eval_differentiable hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change alg_hom_eval_complex i τ ρ _ w = poly_eval_complex i τ P w * (poly_eval_complex i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem field_elem_eval_finset_sum (hS : torsion_valuation_setup i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → intermediate_field_from_ratio hM ρ) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, field_elem_eval i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [field_elem_eval_algebra_map (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, field_elem_eval_add hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem eval_finset_prod_complex_poly_evaluation (hS : torsion_valuation_setup i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → intermediate_field_from_ratio hM ρ) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, field_elem_eval i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [field_elem_eval_algebra_map (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, field_elem_eval_mul hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem eval_pow_complex_poly_evaluation (hS : torsion_valuation_setup i τ ρ) (a : intermediate_field_from_ratio hM ρ) (n : ℕ) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (a ^ n) z = field_elem_eval i τ a z ^ n := by
  filter_upwards [eval_finset_prod_complex_poly_evaluation hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem eval_matrix_det (hS : torsion_valuation_setup i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (intermediate_field_from_ratio hM ρ)) :
    ∀ᶠ z in cozero_open_filter g,
      field_elem_eval i τ A.det z = (Matrix.of fun j k => field_elem_eval i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in cozero_open_filter g, ∀ σ : Equiv.Perm (Fin n),
      field_elem_eval i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, field_elem_eval i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [eval_finset_prod_complex_poly_evaluation hS Finset.univ (fun j => A (σ j) j),
      field_elem_eval_neg hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, field_elem_eval_finset_sum hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end complex_poly_evaluation

end bounded_height_framework_2.gaussian_theta_transformations
