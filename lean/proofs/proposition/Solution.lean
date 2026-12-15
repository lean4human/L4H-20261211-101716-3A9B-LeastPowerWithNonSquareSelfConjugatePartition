import Target

/- Adapted from TrureTuring's EvenBaseOddPowerSelfConjugateCMP and
OddPowerSelfConjugateCMP at 5d45f4f66de3bffae2a708d26b4edf216410f0b1.
Copyright 2026 The Omega Institute and contributors. Apache License 2.0, provided
in LICENSE. This adaptation proves the bound for all non-square shapes and
uses only Mathlib for the supporting diagram lemmas. -/

private def IsMAry (m : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ i : ℕ, 0 < μ.rowLen i → ∃ j : ℕ, μ.rowLen i = m ^ j

private def IsCMP (m : ℕ) (μ : YoungDiagram) : Prop :=
  IsMAry m μ ∧ IsMAry m μ.transpose

private theorem row_fiber (μ : YoungDiagram) {w : ℕ} (hw : 0 < w) :
    {i ∈ Finset.range (μ.colLen 0) | μ.rowLen i = w} =
      Finset.range (μ.colLen (w - 1)) \ Finset.range (μ.colLen w) := by
  ext i
  have h₀ : i < μ.colLen 0 ↔ 0 < μ.rowLen i :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  have h₁ : i < μ.colLen (w - 1) ↔ w - 1 < μ.rowLen i :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  have h₂ : i < μ.colLen w ↔ w < μ.rowLen i :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, h₀, h₁, h₂]
  omega

private theorem row_count (μ : YoungDiagram) {w : ℕ} (hw : 0 < w) :
    ({i ∈ Finset.range (μ.colLen 0) | μ.rowLen i = w}.card : ℤ) =
      (μ.colLen (w - 1) : ℤ) - μ.colLen w := by
  rw [row_fiber μ hw, Finset.card_sdiff_of_subset]
  · simp only [Finset.card_range]
    exact Int.ofNat_sub (μ.colLen_anti (w - 1) w (by omega))
  · exact Finset.range_mono (μ.colLen_anti (w - 1) w (by omega))

private theorem part_power (m : ℕ) (μ : YoungDiagram) (hmary : IsMAry m μ)
    {w : ℕ} (hw : w ∈ μ.rowLens) : ∃ j : ℕ, w = m ^ j := by
  rw [YoungDiagram.rowLens] at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact hmary i ((YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (List.mem_range.mp hi))))


private theorem square_modulus (m : ℕ) (μ : YoungDiagram)
    (hcmp : IsCMP m μ) (hne : 0 < μ.rowLen 0) (hself : μ.transpose = μ) :
    ((m : ℤ) - 1) ^ 2 ∣ (μ.card : ℤ) - (2 * (μ.rowLen 0 : ℤ) - 1) := by
  classical
  let S := μ.rowLens.toFinset
  let C (w : ℕ) := {i ∈ Finset.range (μ.colLen 0) | μ.rowLen i = w}.card
  have hs (i : ℕ) (hi : i ∈ Finset.range (μ.colLen 0)) : μ.rowLen i ∈ S := by
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩
  have hcount : (∑ w ∈ S, C w) = μ.colLen 0 := by
    simpa only [Finset.card_range] using
      (Finset.card_eq_sum_card_fiberwise hs).symm
  have harea : (∑ w ∈ S, C w * w) = μ.card := by
    have hh := Finset.sum_fiberwise_of_maps_to hs μ.rowLen
    have hf : ∀ w ∈ S, (∑ i ∈ Finset.range (μ.colLen 0) with μ.rowLen i = w,
        μ.rowLen i) = C w * w := by
      intro w hw
      calc
        _ = ∑ i ∈ Finset.range (μ.colLen 0) with μ.rowLen i = w, w := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (Finset.mem_filter.mp hi).2
        _ = C w * w := by simp [C]
    rw [Finset.sum_congr rfl hf] at hh
    rw [hh, ← μ.sum_rowLens_eq_card, YoungDiagram.rowLens,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hheight : μ.colLen 0 = μ.rowLen 0 := by
    rw [← YoungDiagram.rowLen_transpose, hself]
  have hL : μ.rowLen 0 ∈ S := hs 0 (by simpa [hheight] using hne)
  have hparts (w : ℕ) (hw : w ∈ S) : 0 < w ∧ w ≤ μ.rowLen 0 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact ⟨YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
      (List.mem_range.mp hi)), μ.rowLen_anti 0 i (Nat.zero_le i)⟩
  have hpow (w : ℕ) (hw : w ∈ S) : (m : ℤ) - 1 ∣ (w : ℤ) - 1 := by
    obtain ⟨j, hj⟩ := part_power m μ hcmp.1 (List.mem_toFinset.mp hw)
    rw [hj, Nat.cast_pow]
    exact sub_one_dvd_pow_sub_one (m : ℤ) j
  have hcol (j : ℕ) (hj : 0 < μ.colLen j) :
      (m : ℤ) - 1 ∣ (μ.colLen j : ℤ) - 1 := by
    obtain ⟨k, hk⟩ := hcmp.2 j (by simpa using hj)
    rw [YoungDiagram.rowLen_transpose] at hk
    rw [hk, Nat.cast_pow]
    exact sub_one_dvd_pow_sub_one (m : ℤ) k
  have hmult (w : ℕ) (hw : w ∈ S) :
      (m : ℤ) - 1 ∣ (C w : ℤ) - (if w = μ.rowLen 0 then 1 else 0) := by
    have hwp := (hparts w hw).1
    have hbound := (hparts w hw).2
    have ha : 0 < μ.colLen (w - 1) := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hca := hcol (w - 1) ha
    have hcard := row_count μ hwp
    change (C w : ℤ) = _ at hcard
    rw [hcard]
    by_cases heq : w = μ.rowLen 0
    · have hz : μ.colLen w = 0 := by
        by_contra! hnz
        have hp : (0, w) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hnz)
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hp
        omega
      rw [hz]
      simpa [heq] using hca
    · have hb : 0 < μ.colLen w := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      have hcb := hcol w hb
      have hd := dvd_sub hca hcb
      simpa [heq] using hd
  have hprod (w : ℕ) (hw : w ∈ S) : ((m : ℤ) - 1) ^ 2 ∣
      ((C w : ℤ) - (if w = μ.rowLen 0 then 1 else 0)) * ((w : ℤ) - 1) := by
    simpa [pow_two] using mul_dvd_mul (hmult w hw) (hpow w hw)
  have hsum := Finset.dvd_sum hprod
  have hc : ∑ w ∈ S, (C w : ℤ) = μ.rowLen 0 := by
    exact_mod_cast hcount.trans hheight
  have hn : ∑ w ∈ S, (C w : ℤ) * (w : ℤ) = μ.card := by
    exact_mod_cast harea
  have hid : (∑ w ∈ S,
      ((C w : ℤ) - (if w = μ.rowLen 0 then 1 else 0)) * ((w : ℤ) - 1)) =
      (μ.card : ℤ) - (2 * (μ.rowLen 0 : ℤ) - 1) := by
    simp_rw [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
    simp only [hn, hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hL,
      ite_true]
    ring
  rwa [hid] at hsum


private theorem area_bounds (μ : YoungDiagram) (hne : 0 < μ.rowLen 0)
    (hself : μ.transpose = μ)
    (hnonsquare : ¬ (∃ side : ℕ, ∀ r c : ℕ, (r, c) ∈ μ ↔ r < side ∧ c < side)) :
    2 * μ.rowLen 0 - 1 ≤ μ.card ∧ μ.card < (μ.rowLen 0) ^ 2 := by
  classical
  have hheight : μ.colLen 0 = μ.rowLen 0 := by
    rw [← YoungDiagram.rowLen_transpose, hself]
  have hinter : μ.row 0 ∩ μ.col 0 = {(0, 0)} := by
    ext ⟨i, j⟩
    rw [Finset.mem_inter, YoungDiagram.row_eq_prod, YoungDiagram.col_eq_prod, hheight]
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, _⟩, ⟨_, hj⟩⟩
      exact ⟨hi, hj⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, hne⟩, ⟨hne, rfl⟩⟩
  have hcross : μ.row 0 ∪ μ.col 0 ⊆ μ.cells := by
    intro cell hcell
    rcases Finset.mem_union.mp hcell with hrow | hcol
    · exact (Finset.mem_filter.mp hrow).1
    · exact (Finset.mem_filter.mp hcol).1
  have hcrossCard := Finset.card_le_card hcross
  have hsum := Finset.card_union_add_card_inter (μ.row 0) (μ.col 0)
  rw [hinter, Finset.card_singleton, ← YoungDiagram.rowLen_eq_card,
    ← YoungDiagram.colLen_eq_card, hheight] at hsum
  change (μ.row 0 ∪ μ.col 0).card ≤ μ.card at hcrossCard
  refine ⟨by omega, ?_⟩
  have hbox : μ.cells ⊆ Finset.range (μ.rowLen 0) ×ˢ Finset.range (μ.rowLen 0) := by
    intro ⟨i, j⟩ hcell
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp hcell
    have hi := YoungDiagram.mem_iff_lt_colLen.mp hcell
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨hi.trans_le ((μ.colLen_anti 0 j (Nat.zero_le j)).trans_eq hheight),
      hj.trans_le (μ.rowLen_anti 0 i (Nat.zero_le i))⟩
  have hstrict : μ.cells ⊂ Finset.range (μ.rowLen 0) ×ˢ Finset.range (μ.rowLen 0) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hbox, ?_⟩
    intro heq
    apply hnonsquare
    refine ⟨μ.rowLen 0, fun r c => ?_⟩
    change (r, c) ∈ μ.cells ↔ _
    rw [heq]
    simp
  simpa only [Finset.card_product, Finset.card_range, pow_two] using Finset.card_lt_card hstrict

private theorem lower_bound (m : ℕ) (hm : 2 ≤ m)
    (e : ℕ) (μ : YoungDiagram) (hcard : μ.card = m ^ e)
    (hcmp : IsCMP m μ) (hself : μ.transpose = μ)
    (hnonsquare : ¬ (∃ side : ℕ, ∀ r c : ℕ, (r, c) ∈ μ ↔ r < side ∧ c < side)) :
    m + 1 ≤ e := by
  have hmOne : 1 < m := hm
  have hcells : 0 < μ.cells.card := by
    rw [show μ.cells.card = m ^ e from hcard]
    exact pow_pos (by omega) _
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hcells
  have hne : 0 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp
    (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
  obtain ⟨hcross, hbox⟩ := area_bounds μ hne hself hnonsquare
  have hwidth : 1 < μ.rowLen 0 := by
    by_contra! hle
    have hone : μ.rowLen 0 = 1 := by omega
    rw [hone, one_pow] at hbox
    exact (Nat.not_lt.mpr (show 1 ≤ μ.card from hcells)) hbox
  obtain ⟨K, hK⟩ := hcmp.1 0 hne
  have hpow : StrictMono (fun n : ℕ => m ^ n) := pow_right_strictMono₀ hmOne
  have hKe : K < e := hpow.lt_iff_lt.mp (by
    have hle : μ.rowLen 0 < μ.card := by omega
    simpa only [hK, hcard] using hle)
  have heK : e < 2 * K := hpow.lt_iff_lt.mp (by
    simpa only [hK, hcard, ← pow_mul, Nat.mul_comm K 2] using hbox)
  have hgap : 0 < 2 * K - e ∧ 2 * K - e ≤ e - 2 := by omega

  let d : ℤ := (m : ℤ) - 1
  have hdPos : 0 < d := by
    dsimp [d]
    omega
  have hbase : (1 : ℤ) + d = (m : ℤ) := by
    dsimp [d]
    ring
  have hgeom : d ^ 2 ∣ (m : ℤ) ^ e - (2 * (m : ℤ) ^ K - 1) := by
    simpa only [d, hcard, hK, Nat.cast_pow] using square_modulus m μ hcmp hne hself
  have heRem : d ^ 2 ∣ (m : ℤ) ^ e - d * (e : ℤ) - 1 := by
    simpa only [hbase, one_pow, one_mul] using sq_dvd_add_pow_sub_sub d (1 : ℤ) e
  have hKRem : d ^ 2 ∣ (m : ℤ) ^ K - d * (K : ℤ) - 1 := by
    simpa only [hbase, one_pow, one_mul] using sq_dvd_add_pow_sub_sub d (1 : ℤ) K
  have hmultiple : d ^ 2 ∣ d * (2 * (K : ℤ) - (e : ℤ)) := by
    convert dvd_sub (dvd_sub heRem (dvd_add hKRem hKRem)) hgeom using 1
    ring
  have hdiv : d ∣ 2 * (K : ℤ) - (e : ℤ) :=
    Int.dvd_of_mul_dvd_mul_left hdPos.ne' (by simpa only [pow_two] using hmultiple)
  have hgapCast : ((2 * K - e : ℕ) : ℤ) = 2 * (K : ℤ) - (e : ℤ) := by
    rw [Nat.cast_sub heK.le, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hgapCast] at hdiv
  have hle : d ≤ ((2 * K - e : ℕ) : ℤ) :=
    Int.le_of_dvd (by exact_mod_cast hgap.1) hdiv
  dsimp [d] at hle
  omega

private def rectangles (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1)).biUnion fun j =>
    Finset.range (m ^ j) ×ˢ Finset.range (m ^ (m - j))

private theorem mem_rectangles (m r c : ℕ) :
    (r, c) ∈ rectangles m ↔ ∃ j ≤ m, r < m ^ j ∧ c < m ^ (m - j) := by
  simp [rectangles]

/-- The diagram of Flowers and Lockard, with row-band boundaries at powers of the base. -/
private def publishedDiagram (m : ℕ) : YoungDiagram where
  cells := rectangles m
  isLowerSet := by
    intro b a hab hb
    obtain ⟨j, hj, hr, hc⟩ := (mem_rectangles m b.1 b.2).mp hb
    exact (mem_rectangles m a.1 a.2).mpr
      ⟨j, hj, hab.1.trans_lt hr, hab.2.trans_lt hc⟩

private theorem published_transpose (m : ℕ) :
    (publishedDiagram m).transpose = publishedDiagram m := by
  have swap_mem (r c : ℕ) (h : (r, c) ∈ rectangles m) : (c, r) ∈ rectangles m := by
    obtain ⟨j, hj, hr, hc⟩ := (mem_rectangles m r c).mp h
    apply (mem_rectangles m c r).mpr
    refine ⟨m - j, Nat.sub_le .., hc, ?_⟩
    rwa [show m - (m - j) = j by omega]
  apply SetLike.ext
  intro ⟨r, c⟩
  rw [YoungDiagram.mem_transpose]
  exact ⟨swap_mem c r, swap_mem r c⟩

private theorem mem_first_rectangle {m r c j : ℕ} (hm : 2 ≤ m) (hj : j ≤ m)
    (hr : r < m ^ j) (hfirst : ∀ k < j, m ^ k ≤ r) :
    (r, c) ∈ rectangles m ↔ c < m ^ (m - j) := by
  constructor
  · intro h
    obtain ⟨k, _, hrk, hck⟩ := (mem_rectangles m r c).mp h
    have hjk : j ≤ k := by
      by_contra! hkj
      exact (not_lt_of_ge (hfirst k hkj)) hrk
    have hpow : Monotone (fun n : ℕ => m ^ n) := (pow_right_strictMono₀ hm).monotone
    exact hck.trans_le (hpow (by omega))
  · intro hc
    exact (mem_rectangles m r c).mpr ⟨j, hj, hr, hc⟩

private theorem first_eligible (m r c : ℕ) (h : (r, c) ∈ rectangles m) :
    ∃ j ≤ m, r < m ^ j ∧ ∀ k < j, m ^ k ≤ r := by
  obtain ⟨k, hk, hr, _⟩ := (mem_rectangles m r c).mp h
  have hex : ∃ j, r < m ^ j := ⟨k, hr⟩
  exact ⟨Nat.find hex, (Nat.find_min' hex hr).trans hk, Nat.find_spec hex,
    fun i hi => Nat.le_of_not_gt (Nat.find_min hex hi)⟩

private theorem published_mary (m : ℕ) (hm : 2 ≤ m) : IsMAry m (publishedDiagram m) := by
  intro r hpos
  have hcell : (r, 0) ∈ publishedDiagram m := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
  obtain ⟨j, hj, hr, hfirst⟩ := first_eligible m r 0 hcell
  exact ⟨m - j, eq_of_forall_lt_iff fun c =>
    YoungDiagram.mem_iff_lt_rowLen.symm.trans (mem_first_rectangle hm hj hr hfirst)⟩

private def rowBand (m k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (m ^ k) (m ^ (k + 1)) ×ˢ Finset.range (m ^ (m - (k + 1)))

private theorem rectangles_eq_bands (m : ℕ) (hm : 2 ≤ m) :
    rectangles m = ({0} ×ˢ Finset.range (m ^ m)) ∪
      (Finset.range m).biUnion (rowBand m) := by
  ext ⟨r, c⟩
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range, rowBand, Finset.mem_Ico]
  constructor
  · intro h
    obtain ⟨j, hj, hr, hfirst⟩ := first_eligible m r c h
    have hc := (mem_first_rectangle hm hj hr hfirst).mp h
    cases j with
    | zero =>
      rw [pow_zero] at hr
      exact Or.inl ⟨by omega, by simpa only [Nat.sub_zero] using hc⟩
    | succ j =>
      exact Or.inr ⟨j, by omega, ⟨hfirst j (Nat.lt_succ_self j), hr⟩, hc⟩
  · rintro (⟨rfl, hc⟩ | ⟨j, hj, ⟨_, hr⟩, hc⟩)
    · exact (mem_rectangles m 0 c).mpr ⟨0, Nat.zero_le m, by simp, by simpa using hc⟩
    · exact (mem_rectangles m r c).mpr ⟨j + 1, by omega, hr, hc⟩

private theorem published_card (m : ℕ) (hm : 2 ≤ m) :
    (publishedDiagram m).card = m ^ (m + 1) := by
  have hmono : Monotone (fun n : ℕ => m ^ n) := (pow_right_strictMono₀ hm).monotone
  have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint (rowBand m) := by
    intro i _ j _ hij
    have band_disjoint (a b : ℕ) (hab : a < b) :
        Disjoint (rowBand m a) (rowBand m b) := by
      rw [Finset.disjoint_left]
      intro ⟨r, c⟩ ha hb
      simp only [rowBand, Finset.mem_product, Finset.mem_Ico] at ha hb
      exact (not_lt_of_ge ((hmono hab).trans hb.1.1)) ha.1.2
    rcases lt_or_gt_of_ne hij with h | h
    · exact band_disjoint i j h
    · exact (band_disjoint j i h).symm
  have htop : Disjoint ({0} ×ˢ Finset.range (m ^ m))
      ((Finset.range m).biUnion (rowBand m)) := by
    rw [Finset.disjoint_left]
    intro ⟨r, c⟩ hr hband
    simp only [Finset.mem_product, Finset.mem_singleton] at hr
    obtain ⟨rfl, _⟩ := hr
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hband
    simp only [rowBand, Finset.mem_product, Finset.mem_Ico] at hj
    exact (Nat.not_le_of_gt (pow_pos (by omega : 0 < m) j)) hj.1.1
  have hband (j : ℕ) (hj : j ∈ Finset.range m) :
      (rowBand m j).card = m ^ m - m ^ (m - 1) := by
    have hjm := Finset.mem_range.mp hj
    rw [rowBand, Finset.card_product, Nat.card_Ico, Finset.card_range,
      Nat.sub_mul, ← pow_add, ← pow_add]
    rw [show j + 1 + (m - (j + 1)) = m by omega,
      show j + (m - (j + 1)) = m - 1 by omega]
  change (rectangles m).card = _
  rw [rectangles_eq_bands m hm, Finset.card_union_of_disjoint htop, Finset.card_biUnion hdisj,
    Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul,
    Finset.sum_congr rfl hband, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change m ^ m + m * (m ^ m - m ^ (m - 1)) = _
  rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ', show (m - 1) + 1 = m by omega]
  exact Nat.add_sub_of_le (hmono (Nat.le_succ m))


private theorem published_nonsquare (m : ℕ) (hm : 2 ≤ m) :
    ¬ ∃ side : ℕ, ∀ r c : ℕ, (r, c) ∈ publishedDiagram m ↔ r < side ∧ c < side := by
  rintro ⟨side, hs⟩
  have hmPow : 1 < m ^ m := one_lt_pow₀ (by omega) (by omega)
  have haxis : (0, 1) ∈ publishedDiagram m :=
    (mem_rectangles m 0 1).mpr ⟨0, by omega, by simp, by simpa using hmPow⟩
  have h0 : 0 < side := ((hs 0 1).mp haxis).1
  have hside : side = m ^ m := eq_of_forall_lt_iff fun c => by
    have hr : (0, c) ∈ rectangles m ↔ c < m ^ m := by
      simpa using (mem_first_rectangle (m := m) (r := 0) (c := c) (j := 0)
        hm (Nat.zero_le m) (by simp) (by simp))
    exact (and_iff_right h0).symm.trans ((hs 0 c).symm.trans hr)
  let t := m ^ m - 1
  have ht : t < side := by omega
  obtain ⟨j, hj, hrow, hcol⟩ := (mem_rectangles m t t).mp ((hs t t).mpr ⟨ht, ht⟩)
  have hpow : StrictMono (fun a : ℕ => m ^ a) := pow_right_strictMono₀ hm
  have hjm : m ≤ j := by
    apply hpow.le_iff_le.mp
    omega
  have hmj : m ≤ m - j := by
    apply hpow.le_iff_le.mp
    omega
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  refine ⟨publishedDiagram m, mem_rectangles m, ?_, ?_⟩
  · refine ⟨published_card m hm, published_transpose m, published_mary m hm, ?_,
      published_nonsquare m hm⟩
    simpa only [published_transpose, IsMAry] using published_mary m hm
  · rintro e μ ⟨hcard, hself, hrows, hcols, hnonsquare⟩
    exact lower_bound m hm e μ hcard ⟨hrows, hcols⟩ hself hnonsquare
