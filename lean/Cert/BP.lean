import AK.Boxes
import AK.PointSound
import Cert.RP0
import Cert.RP1
import Cert.RP2
import Cert.RP3
import Cert.RP4
import Cert.RP5
import Cert.RP6
import Cert.RP7
import Cert.RP8
import Cert.RP9
import Cert.TP1
import Cert.TP2
import Cert.TP3
import Cert.TP4
import Cert.TP5
import Cert.TP6
import Cert.TP7
import Cert.TP8
import Cert.TP9
import Cert.TP10
import Cert.TP11
import Cert.TP12
import Cert.TP13
import Cert.TP14
import Cert.TP15
import Cert.TP16
import Cert.TP17
import Cert.TP18
import Cert.TP19
import Cert.TP20
import Cert.TP21
import Cert.TP22
import Cert.TP23
import Cert.TP24
import Cert.TP25
import Cert.TP26
import Cert.TP27

/-! # Box P: biases from 0.4000000 to 0.4000000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsP : RunsG tabP 23068 bdP brP 10 where
  half := halfP
  bd := bdcP
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrP⟩
  small := smallP
  rows := fun k hk => by
    have hk : k < 346 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsP1⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsP2⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsP3⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsP4⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsP5⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsP6⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsP7⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsP8⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsP9⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsP10⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsP11⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsP12⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsP13⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsP14⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsP15⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsP16⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsP17⟩
    rcases Nat.lt_or_ge k 180 with h | h
    · exact ⟨170, 10, by omega, by omega, rowsP18⟩
    rcases Nat.lt_or_ge k 190 with h | h
    · exact ⟨180, 10, by omega, by omega, rowsP19⟩
    rcases Nat.lt_or_ge k 200 with h | h
    · exact ⟨190, 10, by omega, by omega, rowsP20⟩
    rcases Nat.lt_or_ge k 210 with h | h
    · exact ⟨200, 10, by omega, by omega, rowsP21⟩
    rcases Nat.lt_or_ge k 220 with h | h
    · exact ⟨210, 10, by omega, by omega, rowsP22⟩
    rcases Nat.lt_or_ge k 230 with h | h
    · exact ⟨220, 10, by omega, by omega, rowsP23⟩
    rcases Nat.lt_or_ge k 240 with h | h
    · exact ⟨230, 10, by omega, by omega, rowsP24⟩
    rcases Nat.lt_or_ge k 250 with h | h
    · exact ⟨240, 10, by omega, by omega, rowsP25⟩
    rcases Nat.lt_or_ge k 260 with h | h
    · exact ⟨250, 10, by omega, by omega, rowsP26⟩
    rcases Nat.lt_or_ge k 270 with h | h
    · exact ⟨260, 10, by omega, by omega, rowsP27⟩
    rcases Nat.lt_or_ge k 280 with h | h
    · exact ⟨270, 10, by omega, by omega, rowsP28⟩
    rcases Nat.lt_or_ge k 290 with h | h
    · exact ⟨280, 10, by omega, by omega, rowsP29⟩
    rcases Nat.lt_or_ge k 300 with h | h
    · exact ⟨290, 10, by omega, by omega, rowsP30⟩
    rcases Nat.lt_or_ge k 310 with h | h
    · exact ⟨300, 10, by omega, by omega, rowsP31⟩
    rcases Nat.lt_or_ge k 320 with h | h
    · exact ⟨310, 10, by omega, by omega, rowsP32⟩
    rcases Nat.lt_or_ge k 330 with h | h
    · exact ⟨320, 10, by omega, by omega, rowsP33⟩
    rcases Nat.lt_or_ge k 340 with h | h
    · exact ⟨330, 10, by omega, by omega, rowsP34⟩
    exact ⟨340, 6, by omega, by omega, rowsP35⟩
  len := lenP
  cant := cantP
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsP⟩
  fits := fitsP
  pos := posP

theorem hP : nth scP.h 0 = 0 := by decide +kernel

theorem yP0 : scP.ZOK zP0 := PZ.run_ok hP (List.forall_mem_nil _) rP0
theorem pP0 : scP.TieOK qP0 := PZ.tie rfl yP0 sP0
theorem yP1 : scP.ZOK zP1 := PZ.run_ok hP (List.forall_mem_nil _) rP1
theorem pP1 : scP.TieOK qP1 := PZ.tie rfl yP1 sP1
theorem yP2 : scP.ZOK zP2 := PZ.run_ok hP (List.forall_mem_nil _) rP2
theorem pP2 : scP.TieOK qP2 := PZ.tie rfl yP2 sP2
theorem yP3 : scP.ZOK zP3 := PZ.run_ok hP (List.forall_mem_nil _) rP3
theorem pP3 : scP.TieOK qP3 := PZ.tie rfl yP3 sP3
theorem yP4 : scP.ZOK zP4 := PZ.run_ok hP (List.forall_mem_nil _) rP4
theorem pP4 : scP.TieOK qP4 := PZ.tie rfl yP4 sP4
theorem yP5 : scP.ZOK zP5 := PZ.run_ok hP (List.forall_mem_nil _) rP5
theorem pP5 : scP.TieOK qP5 := PZ.tie rfl yP5 sP5
theorem yP6 : scP.ZOK zP6 := PZ.run_ok hP (List.forall_mem_nil _) rP6
theorem pP6 : scP.TieOK qP6 := PZ.tie rfl yP6 sP6
theorem yP7 : scP.ZOK zP7 := PZ.run_ok hP (List.forall_mem_nil _) rP7
theorem pP7 : scP.TieOK qP7 := PZ.tie rfl yP7 sP7
theorem yP8 : scP.ZOK zP8 := PZ.run_ok hP (List.forall_mem_nil _) rP8
theorem pP8 : scP.TieOK qP8 := PZ.tie rfl yP8 sP8
theorem yP9 : scP.ZOK zP9 := PZ.run_ok hP (List.forall_mem_nil _) rP9
theorem pP9 : scP.TieOK qP9 := PZ.tie rfl yP9 sP9
theorem yP10 : scP.ZOK zP10 := PZ.run_ok hP (List.forall_mem_nil _) rP10
theorem pP10 : scP.TieOK qP10 := PZ.tie rfl yP10 sP10
theorem yP11 : scP.ZOK zP11 := PZ.run_ok hP (List.forall_mem_nil _) rP11
theorem pP11 : scP.TieOK qP11 := PZ.tie rfl yP11 sP11
theorem yP12 : scP.ZOK zP12 := PZ.run_ok hP (List.forall_mem_nil _) rP12
theorem pP12 : scP.TieOK qP12 := PZ.tie rfl yP12 sP12
theorem yP13 : scP.ZOK zP13 := PZ.run_ok hP (List.forall_mem_nil _) rP13
theorem pP13 : scP.TieOK qP13 := PZ.tie rfl yP13 sP13
theorem yP14 : scP.ZOK zP14 := PZ.run_ok hP (List.forall_mem_nil _) rP14
theorem pP14 : scP.TieOK qP14 := PZ.tie rfl yP14 sP14
theorem yP15 : scP.ZOK zP15 := PZ.run_ok hP (List.forall_mem_nil _) rP15
theorem pP15 : scP.TieOK qP15 := PZ.tie rfl yP15 sP15
theorem yP16 : scP.ZOK zP16 := PZ.run_ok hP (List.forall_mem_nil _) rP16
theorem pP16 : scP.TieOK qP16 := PZ.tie rfl yP16 sP16
theorem yP17 : scP.ZOK zP17 := PZ.run_ok hP (List.forall_mem_nil _) rP17
theorem pP17 : scP.TieOK qP17 := PZ.tie rfl yP17 sP17
theorem yP18 : scP.ZOK zP18 := PZ.run_ok hP (List.forall_mem_nil _) rP18
theorem pP18 : scP.TieOK qP18 := PZ.tie rfl yP18 sP18
theorem yP19 : scP.ZOK zP19 := PZ.run_ok hP (List.forall_mem_nil _) rP19
theorem pP19 : scP.TieOK qP19 := PZ.tie rfl yP19 sP19
theorem yP20 : scP.ZOK zP20 := PZ.run_ok hP (List.forall_mem_nil _) rP20
theorem pP20 : scP.TieOK qP20 := PZ.tie rfl yP20 sP20
theorem yP21 : scP.ZOK zP21 := PZ.run_ok hP (List.forall_mem_nil _) rP21
theorem pP21 : scP.TieOK qP21 := PZ.tie rfl yP21 sP21
theorem yP22 : scP.ZOK zP22 := PZ.run_ok hP (List.forall_mem_nil _) rP22
theorem pP22 : scP.TieOK qP22 := PZ.tie rfl yP22 sP22
theorem yP23 : scP.ZOK zP23 := PZ.run_ok hP (List.forall_mem_nil _) rP23
theorem pP23 : scP.TieOK qP23 := PZ.tie rfl yP23 sP23
theorem yP24 : scP.ZOK zP24 := PZ.run_ok hP (List.forall_mem_nil _) rP24
theorem pP24 : scP.TieOK qP24 := PZ.tie rfl yP24 sP24
theorem yP25 : scP.ZOK zP25 := PZ.run_ok hP (List.forall_mem_nil _) rP25
theorem pP25 : scP.TieOK qP25 := PZ.tie rfl yP25 sP25
theorem yP26 : scP.ZOK zP26 := PZ.run_ok hP (List.forall_mem_nil _) rP26
theorem pP26 : scP.TieOK qP26 := PZ.tie rfl yP26 sP26
theorem yP27 : scP.ZOK zP27 := PZ.run_ok hP (List.forall_mem_nil _) rP27
theorem pP27 : scP.TieOK qP27 := PZ.tie rfl yP27 sP27
theorem yP28 : scP.ZOK zP28 := PZ.run_ok hP (List.forall_mem_nil _) rP28
theorem pP28 : scP.TieOK qP28 := PZ.tie rfl yP28 sP28
theorem yP29 : scP.ZOK zP29 := PZ.run_ok hP (List.forall_mem_nil _) rP29
theorem pP29 : scP.TieOK qP29 := PZ.tie rfl yP29 sP29
theorem yP30 : scP.ZOK zP30 := PZ.run_ok hP (List.forall_mem_nil _) rP30
theorem pP30 : scP.TieOK qP30 := PZ.tie rfl yP30 sP30
theorem yP31 : scP.ZOK zP31 := PZ.run_ok hP (List.forall_mem_nil _) rP31
theorem pP31 : scP.TieOK qP31 := PZ.tie rfl yP31 sP31
theorem yP32 : scP.ZOK zP32 := PZ.run_ok hP (List.forall_mem_nil _) rP32
theorem pP32 : scP.TieOK qP32 := PZ.tie rfl yP32 sP32
theorem yP33 : scP.ZOK zP33 := PZ.run_ok hP (List.forall_mem_nil _) rP33
theorem pP33 : scP.TieOK qP33 := PZ.tie rfl yP33 sP33
theorem yP34 : scP.ZOK zP34 := PZ.run_ok hP (List.forall_mem_nil _) rP34
theorem pP34 : scP.TieOK qP34 := PZ.tie rfl yP34 sP34
theorem yP35 : scP.ZOK zP35 := PZ.run_ok hP (List.forall_mem_nil _) rP35
theorem pP35 : scP.TieOK qP35 := PZ.tie rfl yP35 sP35
theorem yP36 : scP.ZOK zP36 := PZ.run_ok hP (List.forall_mem_nil _) rP36
theorem pP36 : scP.TieOK qP36 := PZ.tie rfl yP36 sP36
theorem yP37 : scP.ZOK zP37 := PZ.run_ok hP (List.forall_mem_nil _) rP37
theorem pP37 : scP.TieOK qP37 := PZ.tie rfl yP37 sP37
theorem yP38 : scP.ZOK zP38 := PZ.run_ok hP (List.forall_mem_nil _) rP38
theorem pP38 : scP.TieOK qP38 := PZ.tie rfl yP38 sP38
theorem yP39 : scP.ZOK zP39 := PZ.run_ok hP (List.forall_mem_nil _) rP39
theorem pP39 : scP.TieOK qP39 := PZ.tie rfl yP39 sP39
theorem yP40 : scP.ZOK zP40 := PZ.run_ok hP (List.forall_mem_nil _) rP40
theorem pP40 : scP.TieOK qP40 := PZ.tie rfl yP40 sP40
theorem yP41 : scP.ZOK zP41 := PZ.run_ok hP (List.forall_mem_nil _) rP41
theorem pP41 : scP.TieOK qP41 := PZ.tie rfl yP41 sP41
theorem yP42 : scP.ZOK zP42 := PZ.run_ok hP (List.forall_mem_nil _) rP42
theorem pP42 : scP.TieOK qP42 := PZ.tie rfl yP42 sP42
theorem yP43 : scP.ZOK zP43 := PZ.run_ok hP (List.forall_mem_nil _) rP43
theorem pP43 : scP.TieOK qP43 := PZ.tie rfl yP43 sP43
theorem yP44 : scP.ZOK zP44 := PZ.run_ok hP (List.forall_mem_nil _) rP44
theorem pP44 : scP.TieOK qP44 := PZ.tie rfl yP44 sP44
theorem yP45 : scP.ZOK zP45 := PZ.run_ok hP (List.forall_mem_nil _) rP45
theorem pP45 : scP.TieOK qP45 := PZ.tie rfl yP45 sP45
theorem yP46 : scP.ZOK zP46 := PZ.run_ok hP (List.forall_mem_nil _) rP46
theorem yP47 : scP.ZOK zP47 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP46, List.forall_mem_nil _⟩) rP47
theorem pP47 : scP.TieOK qP47 := PZ.tie rfl yP47 sP47
theorem yP48 : scP.ZOK zP48 := PZ.run_ok hP (List.forall_mem_nil _) rP48
theorem pP48 : scP.TieOK qP48 := PZ.tie rfl yP48 sP48
theorem yP49 : scP.ZOK zP49 := PZ.run_ok hP (List.forall_mem_nil _) rP49
theorem pP49 : scP.TieOK qP49 := PZ.tie rfl yP49 sP49
theorem yP50 : scP.ZOK zP50 := PZ.run_ok hP (List.forall_mem_nil _) rP50
theorem pP50 : scP.TieOK qP50 := PZ.tie rfl yP50 sP50
theorem yP51 : scP.ZOK zP51 := PZ.run_ok hP (List.forall_mem_nil _) rP51
theorem pP51 : scP.TieOK qP51 := PZ.tie rfl yP51 sP51
theorem yP52 : scP.ZOK zP52 := PZ.run_ok hP (List.forall_mem_nil _) rP52
theorem pP52 : scP.TieOK qP52 := PZ.tie rfl yP52 sP52
theorem yP53 : scP.ZOK zP53 := PZ.run_ok hP (List.forall_mem_nil _) rP53
theorem pP53 : scP.TieOK qP53 := PZ.tie rfl yP53 sP53
theorem yP54 : scP.ZOK zP54 := PZ.run_ok hP (List.forall_mem_nil _) rP54
theorem pP54 : scP.TieOK qP54 := PZ.tie rfl yP54 sP54
theorem yP55 : scP.ZOK zP55 := PZ.run_ok hP (List.forall_mem_nil _) rP55
theorem pP55 : scP.TieOK qP55 := PZ.tie rfl yP55 sP55
theorem yP56 : scP.ZOK zP56 := PZ.run_ok hP (List.forall_mem_nil _) rP56
theorem pP56 : scP.TieOK qP56 := PZ.tie rfl yP56 sP56
theorem yP57 : scP.ZOK zP57 := PZ.run_ok hP (List.forall_mem_nil _) rP57
theorem pP57 : scP.TieOK qP57 := PZ.tie rfl yP57 sP57
theorem yP58 : scP.ZOK zP58 := PZ.run_ok hP (List.forall_mem_nil _) rP58
theorem pP58 : scP.TieOK qP58 := PZ.tie rfl yP58 sP58
theorem yP59 : scP.ZOK zP59 := PZ.run_ok hP (List.forall_mem_nil _) rP59
theorem pP59 : scP.TieOK qP59 := PZ.tie rfl yP59 sP59
theorem yP60 : scP.ZOK zP60 := PZ.run_ok hP (List.forall_mem_nil _) rP60
theorem pP60 : scP.TieOK qP60 := PZ.tie rfl yP60 sP60
theorem yP61 : scP.ZOK zP61 := PZ.run_ok hP (List.forall_mem_nil _) rP61
theorem pP61 : scP.TieOK qP61 := PZ.tie rfl yP61 sP61
theorem yP62 : scP.ZOK zP62 := PZ.run_ok hP (List.forall_mem_nil _) rP62
theorem pP62 : scP.TieOK qP62 := PZ.tie rfl yP62 sP62
theorem yP63 : scP.ZOK zP63 := PZ.run_ok hP (List.forall_mem_nil _) rP63
theorem pP63 : scP.TieOK qP63 := PZ.tie rfl yP63 sP63
theorem yP64 : scP.ZOK zP64 := PZ.run_ok hP (List.forall_mem_nil _) rP64
theorem pP64 : scP.TieOK qP64 := PZ.tie rfl yP64 sP64
theorem yP65 : scP.ZOK zP65 := PZ.run_ok hP (List.forall_mem_nil _) rP65
theorem pP65 : scP.TieOK qP65 := PZ.tie rfl yP65 sP65
theorem yP66 : scP.ZOK zP66 := PZ.run_ok hP (List.forall_mem_nil _) rP66
theorem pP66 : scP.TieOK qP66 := PZ.tie rfl yP66 sP66
theorem yP67 : scP.ZOK zP67 := PZ.run_ok hP (List.forall_mem_nil _) rP67
theorem pP67 : scP.TieOK qP67 := PZ.tie rfl yP67 sP67
theorem yP68 : scP.ZOK zP68 := PZ.run_ok hP (List.forall_mem_nil _) rP68
theorem pP68 : scP.TieOK qP68 := PZ.tie rfl yP68 sP68
theorem yP69 : scP.ZOK zP69 := PZ.run_ok hP (List.forall_mem_nil _) rP69
theorem pP69 : scP.TieOK qP69 := PZ.tie rfl yP69 sP69
theorem yP70 : scP.ZOK zP70 := PZ.run_ok hP (List.forall_mem_nil _) rP70
theorem pP70 : scP.TieOK qP70 := PZ.tie rfl yP70 sP70
theorem yP71 : scP.ZOK zP71 := PZ.run_ok hP (List.forall_mem_nil _) rP71
theorem pP71 : scP.TieOK qP71 := PZ.tie rfl yP71 sP71
theorem yP72 : scP.ZOK zP72 := PZ.run_ok hP (List.forall_mem_nil _) rP72
theorem pP72 : scP.TieOK qP72 := PZ.tie rfl yP72 sP72
theorem yP73 : scP.ZOK zP73 := PZ.run_ok hP (List.forall_mem_nil _) rP73
theorem pP73 : scP.TieOK qP73 := PZ.tie rfl yP73 sP73
theorem yP74 : scP.ZOK zP74 := PZ.run_ok hP (List.forall_mem_nil _) rP74
theorem pP74 : scP.TieOK qP74 := PZ.tie rfl yP74 sP74
theorem yP75 : scP.ZOK zP75 := PZ.run_ok hP (List.forall_mem_nil _) rP75
theorem pP75 : scP.TieOK qP75 := PZ.tie rfl yP75 sP75
theorem yP76 : scP.ZOK zP76 := PZ.run_ok hP (List.forall_mem_nil _) rP76
theorem pP76 : scP.TieOK qP76 := PZ.tie rfl yP76 sP76
theorem yP77 : scP.ZOK zP77 := PZ.run_ok hP (List.forall_mem_nil _) rP77
theorem pP77 : scP.TieOK qP77 := PZ.tie rfl yP77 sP77
theorem yP78 : scP.ZOK zP78 := PZ.run_ok hP (List.forall_mem_nil _) rP78
theorem pP78 : scP.TieOK qP78 := PZ.tie rfl yP78 sP78
theorem yP79 : scP.ZOK zP79 := PZ.run_ok hP (List.forall_mem_nil _) rP79
theorem pP79 : scP.TieOK qP79 := PZ.tie rfl yP79 sP79
theorem yP80 : scP.ZOK zP80 := PZ.run_ok hP (List.forall_mem_nil _) rP80
theorem pP80 : scP.TieOK qP80 := PZ.tie rfl yP80 sP80
theorem yP81 : scP.ZOK zP81 := PZ.run_ok hP (List.forall_mem_nil _) rP81
theorem pP81 : scP.TieOK qP81 := PZ.tie rfl yP81 sP81
theorem yP82 : scP.ZOK zP82 := PZ.run_ok hP (List.forall_mem_nil _) rP82
theorem pP82 : scP.TieOK qP82 := PZ.tie rfl yP82 sP82
theorem yP83 : scP.ZOK zP83 := PZ.run_ok hP (List.forall_mem_nil _) rP83
theorem pP83 : scP.TieOK qP83 := PZ.tie rfl yP83 sP83
theorem yP84 : scP.ZOK zP84 := PZ.run_ok hP (List.forall_mem_nil _) rP84
theorem pP84 : scP.TieOK qP84 := PZ.tie rfl yP84 sP84
theorem yP85 : scP.ZOK zP85 := PZ.run_ok hP (List.forall_mem_nil _) rP85
theorem pP85 : scP.TieOK qP85 := PZ.tie rfl yP85 sP85
theorem yP86 : scP.ZOK zP86 := PZ.run_ok hP (List.forall_mem_nil _) rP86
theorem pP86 : scP.TieOK qP86 := PZ.tie rfl yP86 sP86
theorem yP87 : scP.ZOK zP87 := PZ.run_ok hP (List.forall_mem_nil _) rP87
theorem pP87 : scP.TieOK qP87 := PZ.tie rfl yP87 sP87
theorem yP88 : scP.ZOK zP88 := PZ.run_ok hP (List.forall_mem_nil _) rP88
theorem pP88 : scP.TieOK qP88 := PZ.tie rfl yP88 sP88
theorem yP89 : scP.ZOK zP89 := PZ.run_ok hP (List.forall_mem_nil _) rP89
theorem pP89 : scP.TieOK qP89 := PZ.tie rfl yP89 sP89
theorem yP90 : scP.ZOK zP90 := PZ.run_ok hP (List.forall_mem_nil _) rP90
theorem pP90 : scP.TieOK qP90 := PZ.tie rfl yP90 sP90
theorem yP91 : scP.ZOK zP91 := PZ.run_ok hP (List.forall_mem_nil _) rP91
theorem pP91 : scP.TieOK qP91 := PZ.tie rfl yP91 sP91
theorem yP92 : scP.ZOK zP92 := PZ.run_ok hP (List.forall_mem_nil _) rP92
theorem pP92 : scP.TieOK qP92 := PZ.tie rfl yP92 sP92
theorem yP93 : scP.ZOK zP93 := PZ.run_ok hP (List.forall_mem_nil _) rP93
theorem pP93 : scP.TieOK qP93 := PZ.tie rfl yP93 sP93
theorem yP94 : scP.ZOK zP94 := PZ.run_ok hP (List.forall_mem_nil _) rP94
theorem yP95 : scP.ZOK zP95 := PZ.run_ok hP (List.forall_mem_nil _) rP95
theorem yP96 : scP.ZOK zP96 := PZ.run_ok hP (List.forall_mem_nil _) rP96
theorem yP97 : scP.ZOK zP97 := PZ.run_ok hP (List.forall_mem_nil _) rP97
theorem yP98 : scP.ZOK zP98 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP94, List.forall_mem_cons.2 ⟨yP95, List.forall_mem_cons.2 ⟨yP96, List.forall_mem_cons.2 ⟨yP97, List.forall_mem_nil _⟩⟩⟩⟩) rP98
theorem pP98 : scP.TieOK qP98 := PZ.tie rfl yP98 sP98
theorem yP99 : scP.ZOK zP99 := PZ.run_ok hP (List.forall_mem_nil _) rP99
theorem pP99 : scP.TieOK qP99 := PZ.tie rfl yP99 sP99
theorem yP100 : scP.ZOK zP100 := PZ.run_ok hP (List.forall_mem_nil _) rP100
theorem yP101 : scP.ZOK zP101 := PZ.run_ok hP (List.forall_mem_nil _) rP101
theorem yP102 : scP.ZOK zP102 := PZ.run_ok hP (List.forall_mem_nil _) rP102
theorem yP103 : scP.ZOK zP103 := PZ.run_ok hP (List.forall_mem_nil _) rP103
theorem yP104 : scP.ZOK zP104 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP100, List.forall_mem_cons.2 ⟨yP101, List.forall_mem_cons.2 ⟨yP102, List.forall_mem_cons.2 ⟨yP103, List.forall_mem_nil _⟩⟩⟩⟩) rP104
theorem pP104 : scP.TieOK qP104 := PZ.tie rfl yP104 sP104
theorem yP105 : scP.ZOK zP105 := PZ.run_ok hP (List.forall_mem_nil _) rP105
theorem yP106 : scP.ZOK zP106 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP105, List.forall_mem_nil _⟩) rP106
theorem pP106 : scP.TieOK qP106 := PZ.tie rfl yP106 sP106
theorem yP107 : scP.ZOK zP107 := PZ.run_ok hP (List.forall_mem_nil _) rP107
theorem yP108 : scP.ZOK zP108 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP107, List.forall_mem_nil _⟩) rP108
theorem pP108 : scP.TieOK qP108 := PZ.tie rfl yP108 sP108
theorem yP109 : scP.ZOK zP109 := PZ.run_ok hP (List.forall_mem_nil _) rP109
theorem pP109 : scP.TieOK qP109 := PZ.tie rfl yP109 sP109
theorem yP110 : scP.ZOK zP110 := PZ.run_ok hP (List.forall_mem_nil _) rP110
theorem pP110 : scP.TieOK qP110 := PZ.tie rfl yP110 sP110
theorem yP111 : scP.ZOK zP111 := PZ.run_ok hP (List.forall_mem_nil _) rP111
theorem yP112 : scP.ZOK zP112 := PZ.run_ok hP (List.forall_mem_nil _) rP112
theorem yP113 : scP.ZOK zP113 := PZ.run_ok hP (List.forall_mem_nil _) rP113
theorem yP114 : scP.ZOK zP114 := PZ.run_ok hP (List.forall_mem_nil _) rP114
theorem yP115 : scP.ZOK zP115 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP111, List.forall_mem_cons.2 ⟨yP112, List.forall_mem_cons.2 ⟨yP113, List.forall_mem_cons.2 ⟨yP114, List.forall_mem_nil _⟩⟩⟩⟩) rP115
theorem pP115 : scP.TieOK qP115 := PZ.tie rfl yP115 sP115
theorem yP116 : scP.ZOK zP116 := PZ.run_ok hP (List.forall_mem_nil _) rP116
theorem pP116 : scP.TieOK qP116 := PZ.tie rfl yP116 sP116
theorem yP117 : scP.ZOK zP117 := PZ.run_ok hP (List.forall_mem_nil _) rP117
theorem pP117 : scP.TieOK qP117 := PZ.tie rfl yP117 sP117
theorem yP118 : scP.ZOK zP118 := PZ.run_ok hP (List.forall_mem_nil _) rP118
theorem pP118 : scP.TieOK qP118 := PZ.tie rfl yP118 sP118
theorem yP119 : scP.ZOK zP119 := PZ.run_ok hP (List.forall_mem_nil _) rP119
theorem pP119 : scP.TieOK qP119 := PZ.tie rfl yP119 sP119
theorem yP120 : scP.ZOK zP120 := PZ.run_ok hP (List.forall_mem_nil _) rP120
theorem pP120 : scP.TieOK qP120 := PZ.tie rfl yP120 sP120
theorem yP121 : scP.ZOK zP121 := PZ.run_ok hP (List.forall_mem_nil _) rP121
theorem pP121 : scP.TieOK qP121 := PZ.tie rfl yP121 sP121
theorem yP122 : scP.ZOK zP122 := PZ.run_ok hP (List.forall_mem_nil _) rP122
theorem pP122 : scP.TieOK qP122 := PZ.tie rfl yP122 sP122
theorem yP123 : scP.ZOK zP123 := PZ.run_ok hP (List.forall_mem_nil _) rP123
theorem pP123 : scP.TieOK qP123 := PZ.tie rfl yP123 sP123
theorem yP124 : scP.ZOK zP124 := PZ.run_ok hP (List.forall_mem_nil _) rP124
theorem pP124 : scP.TieOK qP124 := PZ.tie rfl yP124 sP124
theorem yP125 : scP.ZOK zP125 := PZ.run_ok hP (List.forall_mem_nil _) rP125
theorem pP125 : scP.TieOK qP125 := PZ.tie rfl yP125 sP125
theorem yP126 : scP.ZOK zP126 := PZ.run_ok hP (List.forall_mem_nil _) rP126
theorem pP126 : scP.TieOK qP126 := PZ.tie rfl yP126 sP126
theorem yP127 : scP.ZOK zP127 := PZ.run_ok hP (List.forall_mem_nil _) rP127
theorem pP127 : scP.TieOK qP127 := PZ.tie rfl yP127 sP127
theorem yP128 : scP.ZOK zP128 := PZ.run_ok hP (List.forall_mem_nil _) rP128
theorem pP128 : scP.TieOK qP128 := PZ.tie rfl yP128 sP128
theorem yP129 : scP.ZOK zP129 := PZ.run_ok hP (List.forall_mem_nil _) rP129
theorem pP129 : scP.TieOK qP129 := PZ.tie rfl yP129 sP129
theorem yP130 : scP.ZOK zP130 := PZ.run_ok hP (List.forall_mem_nil _) rP130
theorem pP130 : scP.TieOK qP130 := PZ.tie rfl yP130 sP130
theorem yP131 : scP.ZOK zP131 := PZ.run_ok hP (List.forall_mem_nil _) rP131
theorem pP131 : scP.TieOK qP131 := PZ.tie rfl yP131 sP131
theorem yP132 : scP.ZOK zP132 := PZ.run_ok hP (List.forall_mem_nil _) rP132
theorem pP132 : scP.TieOK qP132 := PZ.tie rfl yP132 sP132
theorem yP133 : scP.ZOK zP133 := PZ.run_ok hP (List.forall_mem_nil _) rP133
theorem pP133 : scP.TieOK qP133 := PZ.tie rfl yP133 sP133
theorem yP134 : scP.ZOK zP134 := PZ.run_ok hP (List.forall_mem_nil _) rP134
theorem pP134 : scP.TieOK qP134 := PZ.tie rfl yP134 sP134
theorem yP135 : scP.ZOK zP135 := PZ.run_ok hP (List.forall_mem_nil _) rP135
theorem pP135 : scP.TieOK qP135 := PZ.tie rfl yP135 sP135
theorem yP136 : scP.ZOK zP136 := PZ.run_ok hP (List.forall_mem_nil _) rP136
theorem pP136 : scP.TieOK qP136 := PZ.tie rfl yP136 sP136
theorem yP137 : scP.ZOK zP137 := PZ.run_ok hP (List.forall_mem_nil _) rP137
theorem pP137 : scP.TieOK qP137 := PZ.tie rfl yP137 sP137
theorem yP138 : scP.ZOK zP138 := PZ.run_ok hP (List.forall_mem_nil _) rP138
theorem pP138 : scP.TieOK qP138 := PZ.tie rfl yP138 sP138
theorem yP139 : scP.ZOK zP139 := PZ.run_ok hP (List.forall_mem_nil _) rP139
theorem pP139 : scP.TieOK qP139 := PZ.tie rfl yP139 sP139
theorem yP140 : scP.ZOK zP140 := PZ.run_ok hP (List.forall_mem_nil _) rP140
theorem pP140 : scP.TieOK qP140 := PZ.tie rfl yP140 sP140
theorem yP141 : scP.ZOK zP141 := PZ.run_ok hP (List.forall_mem_nil _) rP141
theorem pP141 : scP.TieOK qP141 := PZ.tie rfl yP141 sP141
theorem yP142 : scP.ZOK zP142 := PZ.run_ok hP (List.forall_mem_nil _) rP142
theorem pP142 : scP.TieOK qP142 := PZ.tie rfl yP142 sP142
theorem yP143 : scP.ZOK zP143 := PZ.run_ok hP (List.forall_mem_nil _) rP143
theorem pP143 : scP.TieOK qP143 := PZ.tie rfl yP143 sP143
theorem yP144 : scP.ZOK zP144 := PZ.run_ok hP (List.forall_mem_nil _) rP144
theorem pP144 : scP.TieOK qP144 := PZ.tie rfl yP144 sP144
theorem yP145 : scP.ZOK zP145 := PZ.run_ok hP (List.forall_mem_nil _) rP145
theorem pP145 : scP.TieOK qP145 := PZ.tie rfl yP145 sP145
theorem yP146 : scP.ZOK zP146 := PZ.run_ok hP (List.forall_mem_nil _) rP146
theorem pP146 : scP.TieOK qP146 := PZ.tie rfl yP146 sP146
theorem yP147 : scP.ZOK zP147 := PZ.run_ok hP (List.forall_mem_nil _) rP147
theorem pP147 : scP.TieOK qP147 := PZ.tie rfl yP147 sP147
theorem yP148 : scP.ZOK zP148 := PZ.run_ok hP (List.forall_mem_nil _) rP148
theorem pP148 : scP.TieOK qP148 := PZ.tie rfl yP148 sP148
theorem yP149 : scP.ZOK zP149 := PZ.run_ok hP (List.forall_mem_nil _) rP149
theorem pP149 : scP.TieOK qP149 := PZ.tie rfl yP149 sP149
theorem yP150 : scP.ZOK zP150 := PZ.run_ok hP (List.forall_mem_nil _) rP150
theorem pP150 : scP.TieOK qP150 := PZ.tie rfl yP150 sP150
theorem yP151 : scP.ZOK zP151 := PZ.run_ok hP (List.forall_mem_nil _) rP151
theorem pP151 : scP.TieOK qP151 := PZ.tie rfl yP151 sP151
theorem yP152 : scP.ZOK zP152 := PZ.run_ok hP (List.forall_mem_nil _) rP152
theorem pP152 : scP.TieOK qP152 := PZ.tie rfl yP152 sP152
theorem yP153 : scP.ZOK zP153 := PZ.run_ok hP (List.forall_mem_nil _) rP153
theorem pP153 : scP.TieOK qP153 := PZ.tie rfl yP153 sP153
theorem yP154 : scP.ZOK zP154 := PZ.run_ok hP (List.forall_mem_nil _) rP154
theorem pP154 : scP.TieOK qP154 := PZ.tie rfl yP154 sP154
theorem yP155 : scP.ZOK zP155 := PZ.run_ok hP (List.forall_mem_nil _) rP155
theorem pP155 : scP.TieOK qP155 := PZ.tie rfl yP155 sP155
theorem yP156 : scP.ZOK zP156 := PZ.run_ok hP (List.forall_mem_nil _) rP156
theorem pP156 : scP.TieOK qP156 := PZ.tie rfl yP156 sP156
theorem yP157 : scP.ZOK zP157 := PZ.run_ok hP (List.forall_mem_nil _) rP157
theorem pP157 : scP.TieOK qP157 := PZ.tie rfl yP157 sP157
theorem yP158 : scP.ZOK zP158 := PZ.run_ok hP (List.forall_mem_nil _) rP158
theorem pP158 : scP.TieOK qP158 := PZ.tie rfl yP158 sP158
theorem yP159 : scP.ZOK zP159 := PZ.run_ok hP (List.forall_mem_nil _) rP159
theorem pP159 : scP.TieOK qP159 := PZ.tie rfl yP159 sP159
theorem yP160 : scP.ZOK zP160 := PZ.run_ok hP (List.forall_mem_nil _) rP160
theorem pP160 : scP.TieOK qP160 := PZ.tie rfl yP160 sP160
theorem yP161 : scP.ZOK zP161 := PZ.run_ok hP (List.forall_mem_nil _) rP161
theorem pP161 : scP.TieOK qP161 := PZ.tie rfl yP161 sP161
theorem yP162 : scP.ZOK zP162 := PZ.run_ok hP (List.forall_mem_nil _) rP162
theorem pP162 : scP.TieOK qP162 := PZ.tie rfl yP162 sP162
theorem yP163 : scP.ZOK zP163 := PZ.run_ok hP (List.forall_mem_nil _) rP163
theorem pP163 : scP.TieOK qP163 := PZ.tie rfl yP163 sP163
theorem yP164 : scP.ZOK zP164 := PZ.run_ok hP (List.forall_mem_nil _) rP164
theorem pP164 : scP.TieOK qP164 := PZ.tie rfl yP164 sP164
theorem yP165 : scP.ZOK zP165 := PZ.run_ok hP (List.forall_mem_nil _) rP165
theorem pP165 : scP.TieOK qP165 := PZ.tie rfl yP165 sP165
theorem yP166 : scP.ZOK zP166 := PZ.run_ok hP (List.forall_mem_nil _) rP166
theorem pP166 : scP.TieOK qP166 := PZ.tie rfl yP166 sP166
theorem yP167 : scP.ZOK zP167 := PZ.run_ok hP (List.forall_mem_nil _) rP167
theorem pP167 : scP.TieOK qP167 := PZ.tie rfl yP167 sP167
theorem yP168 : scP.ZOK zP168 := PZ.run_ok hP (List.forall_mem_nil _) rP168
theorem pP168 : scP.TieOK qP168 := PZ.tie rfl yP168 sP168
theorem yP169 : scP.ZOK zP169 := PZ.run_ok hP (List.forall_mem_nil _) rP169
theorem pP169 : scP.TieOK qP169 := PZ.tie rfl yP169 sP169
theorem yP170 : scP.ZOK zP170 := PZ.run_ok hP (List.forall_mem_nil _) rP170
theorem pP170 : scP.TieOK qP170 := PZ.tie rfl yP170 sP170
theorem yP171 : scP.ZOK zP171 := PZ.run_ok hP (List.forall_mem_nil _) rP171
theorem pP171 : scP.TieOK qP171 := PZ.tie rfl yP171 sP171
theorem yP172 : scP.ZOK zP172 := PZ.run_ok hP (List.forall_mem_nil _) rP172
theorem pP172 : scP.TieOK qP172 := PZ.tie rfl yP172 sP172
theorem yP173 : scP.ZOK zP173 := PZ.run_ok hP (List.forall_mem_nil _) rP173
theorem pP173 : scP.TieOK qP173 := PZ.tie rfl yP173 sP173
theorem yP174 : scP.ZOK zP174 := PZ.run_ok hP (List.forall_mem_nil _) rP174
theorem pP174 : scP.TieOK qP174 := PZ.tie rfl yP174 sP174
theorem yP175 : scP.ZOK zP175 := PZ.run_ok hP (List.forall_mem_nil _) rP175
theorem pP175 : scP.TieOK qP175 := PZ.tie rfl yP175 sP175
theorem yP176 : scP.ZOK zP176 := PZ.run_ok hP (List.forall_mem_nil _) rP176
theorem pP176 : scP.TieOK qP176 := PZ.tie rfl yP176 sP176
theorem yP177 : scP.ZOK zP177 := PZ.run_ok hP (List.forall_mem_nil _) rP177
theorem pP177 : scP.TieOK qP177 := PZ.tie rfl yP177 sP177
theorem yP178 : scP.ZOK zP178 := PZ.run_ok hP (List.forall_mem_nil _) rP178
theorem pP178 : scP.TieOK qP178 := PZ.tie rfl yP178 sP178
theorem yP179 : scP.ZOK zP179 := PZ.run_ok hP (List.forall_mem_nil _) rP179
theorem pP179 : scP.TieOK qP179 := PZ.tie rfl yP179 sP179
theorem yP180 : scP.ZOK zP180 := PZ.run_ok hP (List.forall_mem_nil _) rP180
theorem pP180 : scP.TieOK qP180 := PZ.tie rfl yP180 sP180
theorem yP181 : scP.ZOK zP181 := PZ.run_ok hP (List.forall_mem_nil _) rP181
theorem pP181 : scP.TieOK qP181 := PZ.tie rfl yP181 sP181
theorem yP182 : scP.ZOK zP182 := PZ.run_ok hP (List.forall_mem_nil _) rP182
theorem pP182 : scP.TieOK qP182 := PZ.tie rfl yP182 sP182
theorem yP183 : scP.ZOK zP183 := PZ.run_ok hP (List.forall_mem_nil _) rP183
theorem yP184 : scP.ZOK zP184 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP183, List.forall_mem_nil _⟩) rP184
theorem pP184 : scP.TieOK qP184 := PZ.tie rfl yP184 sP184
theorem yP185 : scP.ZOK zP185 := PZ.run_ok hP (List.forall_mem_nil _) rP185
theorem pP185 : scP.TieOK qP185 := PZ.tie rfl yP185 sP185
theorem yP186 : scP.ZOK zP186 := PZ.run_ok hP (List.forall_mem_nil _) rP186
theorem pP186 : scP.TieOK qP186 := PZ.tie rfl yP186 sP186
theorem yP187 : scP.ZOK zP187 := PZ.run_ok hP (List.forall_mem_nil _) rP187
theorem pP187 : scP.TieOK qP187 := PZ.tie rfl yP187 sP187
theorem yP188 : scP.ZOK zP188 := PZ.run_ok hP (List.forall_mem_nil _) rP188
theorem pP188 : scP.TieOK qP188 := PZ.tie rfl yP188 sP188
theorem yP189 : scP.ZOK zP189 := PZ.run_ok hP (List.forall_mem_nil _) rP189
theorem pP189 : scP.TieOK qP189 := PZ.tie rfl yP189 sP189
theorem yP190 : scP.ZOK zP190 := PZ.run_ok hP (List.forall_mem_nil _) rP190
theorem yP191 : scP.ZOK zP191 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP190, List.forall_mem_nil _⟩) rP191
theorem pP191 : scP.TieOK qP191 := PZ.tie rfl yP191 sP191
theorem yP192 : scP.ZOK zP192 := PZ.run_ok hP (List.forall_mem_nil _) rP192
theorem pP192 : scP.TieOK qP192 := PZ.tie rfl yP192 sP192
theorem yP193 : scP.ZOK zP193 := PZ.run_ok hP (List.forall_mem_nil _) rP193
theorem pP193 : scP.TieOK qP193 := PZ.tie rfl yP193 sP193
theorem yP194 : scP.ZOK zP194 := PZ.run_ok hP (List.forall_mem_nil _) rP194
theorem pP194 : scP.TieOK qP194 := PZ.tie rfl yP194 sP194
theorem yP195 : scP.ZOK zP195 := PZ.run_ok hP (List.forall_mem_nil _) rP195
theorem pP195 : scP.TieOK qP195 := PZ.tie rfl yP195 sP195
theorem yP196 : scP.ZOK zP196 := PZ.run_ok hP (List.forall_mem_nil _) rP196
theorem pP196 : scP.TieOK qP196 := PZ.tie rfl yP196 sP196
theorem yP197 : scP.ZOK zP197 := PZ.run_ok hP (List.forall_mem_nil _) rP197
theorem pP197 : scP.TieOK qP197 := PZ.tie rfl yP197 sP197
theorem yP198 : scP.ZOK zP198 := PZ.run_ok hP (List.forall_mem_nil _) rP198
theorem pP198 : scP.TieOK qP198 := PZ.tie rfl yP198 sP198
theorem yP199 : scP.ZOK zP199 := PZ.run_ok hP (List.forall_mem_nil _) rP199
theorem pP199 : scP.TieOK qP199 := PZ.tie rfl yP199 sP199
theorem yP200 : scP.ZOK zP200 := PZ.run_ok hP (List.forall_mem_nil _) rP200
theorem pP200 : scP.TieOK qP200 := PZ.tie rfl yP200 sP200
theorem yP201 : scP.ZOK zP201 := PZ.run_ok hP (List.forall_mem_nil _) rP201
theorem pP201 : scP.TieOK qP201 := PZ.tie rfl yP201 sP201
theorem yP202 : scP.ZOK zP202 := PZ.run_ok hP (List.forall_mem_nil _) rP202
theorem pP202 : scP.TieOK qP202 := PZ.tie rfl yP202 sP202
theorem yP203 : scP.ZOK zP203 := PZ.run_ok hP (List.forall_mem_nil _) rP203
theorem pP203 : scP.TieOK qP203 := PZ.tie rfl yP203 sP203
theorem yP204 : scP.ZOK zP204 := PZ.run_ok hP (List.forall_mem_nil _) rP204
theorem pP204 : scP.TieOK qP204 := PZ.tie rfl yP204 sP204
theorem yP205 : scP.ZOK zP205 := PZ.run_ok hP (List.forall_mem_nil _) rP205
theorem pP205 : scP.TieOK qP205 := PZ.tie rfl yP205 sP205
theorem yP206 : scP.ZOK zP206 := PZ.run_ok hP (List.forall_mem_nil _) rP206
theorem pP206 : scP.TieOK qP206 := PZ.tie rfl yP206 sP206
theorem yP207 : scP.ZOK zP207 := PZ.run_ok hP (List.forall_mem_nil _) rP207
theorem pP207 : scP.TieOK qP207 := PZ.tie rfl yP207 sP207
theorem yP208 : scP.ZOK zP208 := PZ.run_ok hP (List.forall_mem_nil _) rP208
theorem pP208 : scP.TieOK qP208 := PZ.tie rfl yP208 sP208
theorem yP209 : scP.ZOK zP209 := PZ.run_ok hP (List.forall_mem_nil _) rP209
theorem pP209 : scP.TieOK qP209 := PZ.tie rfl yP209 sP209
theorem yP210 : scP.ZOK zP210 := PZ.run_ok hP (List.forall_mem_nil _) rP210
theorem yP211 : scP.ZOK zP211 := PZ.run_ok hP (List.forall_mem_cons.2 ⟨yP210, List.forall_mem_nil _⟩) rP211
theorem pP211 : scP.TieOK qP211 := PZ.tie rfl yP211 sP211
theorem kP0 : scP.Cl nP0 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP0, List.forall_mem_cons.2 ⟨pP1, List.forall_mem_cons.2 ⟨pP2, List.forall_mem_cons.2 ⟨pP3, List.forall_mem_cons.2 ⟨pP4, List.forall_mem_cons.2 ⟨pP5, List.forall_mem_cons.2 ⟨pP6, List.forall_mem_cons.2 ⟨pP7, List.forall_mem_cons.2 ⟨pP8, List.forall_mem_cons.2 ⟨pP9, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cP0
theorem kP1 : scP.Cl nP1 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP1
theorem kP2 : scP.Cl nP2 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP1, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP15, List.forall_mem_cons.2 ⟨pP16, List.forall_mem_cons.2 ⟨pP17, List.forall_mem_cons.2 ⟨pP18, List.forall_mem_cons.2 ⟨pP19, List.forall_mem_cons.2 ⟨pP20, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cP2
theorem kP3 : scP.Cl nP3 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP3
theorem kP4 : scP.Cl nP4 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP3, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP21, List.forall_mem_cons.2 ⟨pP22, List.forall_mem_cons.2 ⟨pP23, List.forall_mem_nil _⟩⟩⟩) cP4
theorem kP5 : scP.Cl nP5 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP27, List.forall_mem_cons.2 ⟨pP28, List.forall_mem_cons.2 ⟨pP29, List.forall_mem_nil _⟩⟩⟩) cP5
theorem kP6 : scP.Cl nP6 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP5, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP24, List.forall_mem_cons.2 ⟨pP25, List.forall_mem_cons.2 ⟨pP26, List.forall_mem_nil _⟩⟩⟩) cP6
theorem kP7 : scP.Cl nP7 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP30, List.forall_mem_cons.2 ⟨pP31, List.forall_mem_cons.2 ⟨pP32, List.forall_mem_nil _⟩⟩⟩) cP7
theorem kP8 : scP.Cl nP8 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP8
theorem kP9 : scP.Cl nP9 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP9
theorem kP10 : scP.Cl nP10 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP9, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cP10
theorem kP11 : scP.Cl nP11 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP6, List.forall_mem_cons.2 ⟨kP7, List.forall_mem_cons.2 ⟨kP8, List.forall_mem_cons.2 ⟨kP10, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pP33, List.forall_mem_cons.2 ⟨pP34, List.forall_mem_cons.2 ⟨pP35, List.forall_mem_cons.2 ⟨pP36, List.forall_mem_cons.2 ⟨pP37, List.forall_mem_cons.2 ⟨pP38, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cP11
theorem kP12 : scP.Cl nP12 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP39, List.forall_mem_cons.2 ⟨pP40, List.forall_mem_cons.2 ⟨pP41, List.forall_mem_cons.2 ⟨pP42, List.forall_mem_nil _⟩⟩⟩⟩) cP12
theorem kP13 : scP.Cl nP13 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP13
theorem kP14 : scP.Cl nP14 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP12, List.forall_mem_cons.2 ⟨kP13, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cP14
theorem kP15 : scP.Cl nP15 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP15
theorem kP16 : scP.Cl nP16 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP15, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cP16
theorem kP17 : scP.Cl nP17 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP17
theorem kP18 : scP.Cl nP18 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP16, List.forall_mem_cons.2 ⟨kP17, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cP18
theorem kP19 : scP.Cl nP19 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP43, List.forall_mem_cons.2 ⟨pP44, List.forall_mem_nil _⟩⟩) cP19
theorem kP20 : scP.Cl nP20 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP45, List.forall_mem_nil _⟩) cP20
theorem kP21 : scP.Cl nP21 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP21
theorem kP22 : scP.Cl nP22 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP0, List.forall_mem_cons.2 ⟨kP2, List.forall_mem_cons.2 ⟨kP4, List.forall_mem_cons.2 ⟨kP11, List.forall_mem_cons.2 ⟨kP14, List.forall_mem_cons.2 ⟨kP18, List.forall_mem_cons.2 ⟨kP19, List.forall_mem_cons.2 ⟨kP20, List.forall_mem_cons.2 ⟨kP21, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pP10, List.forall_mem_cons.2 ⟨pP11, List.forall_mem_cons.2 ⟨pP12, List.forall_mem_cons.2 ⟨pP13, List.forall_mem_cons.2 ⟨pP14, List.forall_mem_cons.2 ⟨pP47, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cP22
theorem kP23 : scP.Cl nP23 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP48, List.forall_mem_cons.2 ⟨pP49, List.forall_mem_cons.2 ⟨pP50, List.forall_mem_cons.2 ⟨pP51, List.forall_mem_nil _⟩⟩⟩⟩) cP23
theorem kP24 : scP.Cl nP24 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP52, List.forall_mem_cons.2 ⟨pP53, List.forall_mem_cons.2 ⟨pP54, List.forall_mem_cons.2 ⟨pP55, List.forall_mem_nil _⟩⟩⟩⟩) cP24
theorem kP25 : scP.Cl nP25 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP56, List.forall_mem_cons.2 ⟨pP57, List.forall_mem_cons.2 ⟨pP58, List.forall_mem_nil _⟩⟩⟩) cP25
theorem kP26 : scP.Cl nP26 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP59, List.forall_mem_cons.2 ⟨pP60, List.forall_mem_cons.2 ⟨pP61, List.forall_mem_nil _⟩⟩⟩) cP26
theorem kP27 : scP.Cl nP27 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP64, List.forall_mem_cons.2 ⟨pP65, List.forall_mem_cons.2 ⟨pP66, List.forall_mem_nil _⟩⟩⟩) cP27
theorem kP28 : scP.Cl nP28 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP67, List.forall_mem_cons.2 ⟨pP68, List.forall_mem_cons.2 ⟨pP69, List.forall_mem_nil _⟩⟩⟩) cP28
theorem kP29 : scP.Cl nP29 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP72, List.forall_mem_cons.2 ⟨pP73, List.forall_mem_cons.2 ⟨pP74, List.forall_mem_nil _⟩⟩⟩) cP29
theorem kP30 : scP.Cl nP30 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP27, List.forall_mem_cons.2 ⟨kP28, List.forall_mem_cons.2 ⟨kP29, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_cons.2 ⟨pP70, List.forall_mem_cons.2 ⟨pP71, List.forall_mem_cons.2 ⟨pP75, List.forall_mem_nil _⟩⟩⟩) cP30
theorem kP31 : scP.Cl nP31 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP31
theorem kP32 : scP.Cl nP32 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP32
theorem kP33 : scP.Cl nP33 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP33
theorem kP34 : scP.Cl nP34 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP32, List.forall_mem_cons.2 ⟨kP33, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cP34
theorem kP35 : scP.Cl nP35 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP31, List.forall_mem_cons.2 ⟨kP34, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pP80, List.forall_mem_nil _⟩) cP35
theorem kP36 : scP.Cl nP36 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP35, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP76, List.forall_mem_cons.2 ⟨pP77, List.forall_mem_cons.2 ⟨pP78, List.forall_mem_cons.2 ⟨pP79, List.forall_mem_nil _⟩⟩⟩⟩) cP36
theorem kP37 : scP.Cl nP37 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP81, List.forall_mem_cons.2 ⟨pP82, List.forall_mem_nil _⟩⟩) cP37
theorem kP38 : scP.Cl nP38 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP83, List.forall_mem_cons.2 ⟨pP84, List.forall_mem_nil _⟩⟩) cP38
theorem kP39 : scP.Cl nP39 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP87, List.forall_mem_cons.2 ⟨pP88, List.forall_mem_nil _⟩⟩) cP39
theorem kP40 : scP.Cl nP40 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP37, List.forall_mem_cons.2 ⟨kP38, List.forall_mem_cons.2 ⟨kP39, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_cons.2 ⟨pP85, List.forall_mem_cons.2 ⟨pP86, List.forall_mem_nil _⟩⟩) cP40
theorem kP41 : scP.Cl nP41 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP89, List.forall_mem_nil _⟩) cP41
theorem kP42 : scP.Cl nP42 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP41, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP90, List.forall_mem_cons.2 ⟨pP91, List.forall_mem_cons.2 ⟨pP92, List.forall_mem_cons.2 ⟨pP93, List.forall_mem_cons.2 ⟨pP98, List.forall_mem_cons.2 ⟨pP99, List.forall_mem_cons.2 ⟨pP104, List.forall_mem_cons.2 ⟨pP106, List.forall_mem_cons.2 ⟨pP108, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cP42
theorem kP43 : scP.Cl nP43 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP43
theorem kP44 : scP.Cl nP44 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP109, List.forall_mem_cons.2 ⟨pP110, List.forall_mem_cons.2 ⟨pP115, List.forall_mem_cons.2 ⟨pP116, List.forall_mem_cons.2 ⟨pP117, List.forall_mem_cons.2 ⟨pP118, List.forall_mem_cons.2 ⟨pP119, List.forall_mem_cons.2 ⟨pP120, List.forall_mem_cons.2 ⟨pP121, List.forall_mem_cons.2 ⟨pP122, List.forall_mem_cons.2 ⟨pP123, List.forall_mem_cons.2 ⟨pP124, List.forall_mem_cons.2 ⟨pP125, List.forall_mem_cons.2 ⟨pP126, List.forall_mem_cons.2 ⟨pP127, List.forall_mem_cons.2 ⟨pP128, List.forall_mem_cons.2 ⟨pP129, List.forall_mem_cons.2 ⟨pP130, List.forall_mem_cons.2 ⟨pP131, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cP44
theorem kP45 : scP.Cl nP45 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP45
theorem kP46 : scP.Cl nP46 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP45, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP132, List.forall_mem_cons.2 ⟨pP133, List.forall_mem_cons.2 ⟨pP134, List.forall_mem_cons.2 ⟨pP135, List.forall_mem_cons.2 ⟨pP136, List.forall_mem_cons.2 ⟨pP137, List.forall_mem_cons.2 ⟨pP138, List.forall_mem_cons.2 ⟨pP139, List.forall_mem_cons.2 ⟨pP140, List.forall_mem_cons.2 ⟨pP141, List.forall_mem_cons.2 ⟨pP142, List.forall_mem_cons.2 ⟨pP143, List.forall_mem_cons.2 ⟨pP144, List.forall_mem_cons.2 ⟨pP145, List.forall_mem_cons.2 ⟨pP146, List.forall_mem_cons.2 ⟨pP147, List.forall_mem_cons.2 ⟨pP148, List.forall_mem_cons.2 ⟨pP149, List.forall_mem_cons.2 ⟨pP150, List.forall_mem_cons.2 ⟨pP151, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cP46
theorem kP47 : scP.Cl nP47 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP22, List.forall_mem_cons.2 ⟨kP23, List.forall_mem_cons.2 ⟨kP24, List.forall_mem_cons.2 ⟨kP25, List.forall_mem_cons.2 ⟨kP26, List.forall_mem_cons.2 ⟨kP30, List.forall_mem_cons.2 ⟨kP36, List.forall_mem_cons.2 ⟨kP40, List.forall_mem_cons.2 ⟨kP42, List.forall_mem_cons.2 ⟨kP43, List.forall_mem_cons.2 ⟨kP44, List.forall_mem_cons.2 ⟨kP46, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pP62, List.forall_mem_cons.2 ⟨pP63, List.forall_mem_nil _⟩⟩) cP47
theorem kP48 : scP.Cl (root true 36) := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP47, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cP48
theorem kP49 : scP.Cl nP49 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP152, List.forall_mem_nil _⟩) cP49
theorem kP50 : scP.Cl nP50 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP50
theorem kP51 : scP.Cl nP51 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP49, List.forall_mem_cons.2 ⟨kP50, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pP153, List.forall_mem_cons.2 ⟨pP154, List.forall_mem_cons.2 ⟨pP155, List.forall_mem_cons.2 ⟨pP156, List.forall_mem_nil _⟩⟩⟩⟩) cP51
theorem kP52 : scP.Cl nP52 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP157, List.forall_mem_cons.2 ⟨pP158, List.forall_mem_cons.2 ⟨pP159, List.forall_mem_nil _⟩⟩⟩) cP52
theorem kP53 : scP.Cl nP53 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP160, List.forall_mem_cons.2 ⟨pP161, List.forall_mem_cons.2 ⟨pP162, List.forall_mem_nil _⟩⟩⟩) cP53
theorem kP54 : scP.Cl nP54 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP54
theorem kP55 : scP.Cl nP55 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP55
theorem kP56 : scP.Cl nP56 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP54, List.forall_mem_cons.2 ⟨kP55, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pP165, List.forall_mem_cons.2 ⟨pP166, List.forall_mem_cons.2 ⟨pP167, List.forall_mem_cons.2 ⟨pP168, List.forall_mem_cons.2 ⟨pP169, List.forall_mem_cons.2 ⟨pP170, List.forall_mem_cons.2 ⟨pP171, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cP56
theorem kP57 : scP.Cl nP57 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP57
theorem kP58 : scP.Cl nP58 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP57, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP172, List.forall_mem_cons.2 ⟨pP173, List.forall_mem_cons.2 ⟨pP174, List.forall_mem_nil _⟩⟩⟩) cP58
theorem kP59 : scP.Cl nP59 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP175, List.forall_mem_cons.2 ⟨pP176, List.forall_mem_cons.2 ⟨pP177, List.forall_mem_nil _⟩⟩⟩) cP59
theorem kP60 : scP.Cl nP60 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP178, List.forall_mem_cons.2 ⟨pP179, List.forall_mem_cons.2 ⟨pP180, List.forall_mem_cons.2 ⟨pP181, List.forall_mem_cons.2 ⟨pP182, List.forall_mem_cons.2 ⟨pP184, List.forall_mem_cons.2 ⟨pP185, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cP60
theorem kP61 : scP.Cl nP61 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP186, List.forall_mem_cons.2 ⟨pP187, List.forall_mem_cons.2 ⟨pP188, List.forall_mem_cons.2 ⟨pP189, List.forall_mem_cons.2 ⟨pP191, List.forall_mem_cons.2 ⟨pP192, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cP61
theorem kP62 : scP.Cl nP62 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP193, List.forall_mem_cons.2 ⟨pP194, List.forall_mem_nil _⟩⟩) cP62
theorem kP63 : scP.Cl nP63 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP63
theorem kP64 : scP.Cl nP64 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP64
theorem kP65 : scP.Cl nP65 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP63, List.forall_mem_cons.2 ⟨kP64, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pP195, List.forall_mem_cons.2 ⟨pP196, List.forall_mem_cons.2 ⟨pP197, List.forall_mem_cons.2 ⟨pP198, List.forall_mem_cons.2 ⟨pP199, List.forall_mem_cons.2 ⟨pP200, List.forall_mem_cons.2 ⟨pP201, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cP65
theorem kP66 : scP.Cl nP66 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP66
theorem kP67 : scP.Cl nP67 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP66, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pP202, List.forall_mem_cons.2 ⟨pP203, List.forall_mem_cons.2 ⟨pP204, List.forall_mem_nil _⟩⟩⟩) cP67
theorem kP68 : scP.Cl nP68 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP68
theorem kP69 : scP.Cl nP69 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP69
theorem kP70 : scP.Cl nP70 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP68, List.forall_mem_cons.2 ⟨kP69, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pP205, List.forall_mem_cons.2 ⟨pP206, List.forall_mem_nil _⟩⟩) cP70
theorem kP71 : scP.Cl nP71 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP207, List.forall_mem_cons.2 ⟨pP208, List.forall_mem_cons.2 ⟨pP209, List.forall_mem_nil _⟩⟩⟩) cP71
theorem kP72 : scP.Cl nP72 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pP211, List.forall_mem_nil _⟩) cP72
theorem kP73 : scP.Cl nP73 := SB.run_ok hP (List.forall_mem_nil _) (List.forall_mem_nil _) cP73
theorem kP74 : scP.Cl nP74 := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP51, List.forall_mem_cons.2 ⟨kP52, List.forall_mem_cons.2 ⟨kP53, List.forall_mem_cons.2 ⟨kP56, List.forall_mem_cons.2 ⟨kP58, List.forall_mem_cons.2 ⟨kP59, List.forall_mem_cons.2 ⟨kP60, List.forall_mem_cons.2 ⟨kP61, List.forall_mem_cons.2 ⟨kP62, List.forall_mem_cons.2 ⟨kP65, List.forall_mem_cons.2 ⟨kP67, List.forall_mem_cons.2 ⟨kP70, List.forall_mem_cons.2 ⟨kP71, List.forall_mem_cons.2 ⟨kP72, List.forall_mem_cons.2 ⟨kP73, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pP163, List.forall_mem_cons.2 ⟨pP164, List.forall_mem_nil _⟩⟩) cP74
theorem kP75 : scP.Cl (root false 36) := SB.run_ok hP (List.forall_mem_cons.2 ⟨kP74, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cP75

/-- **Box P.** -/
theorem boxP : BoxOK 439804651110 439804651111 1 :=
  runsP.box (C := scP) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scP.top 23068 36 276 = true by decide +kernel) kP48 kP75

end AK
