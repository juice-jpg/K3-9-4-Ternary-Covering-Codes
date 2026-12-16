import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck009OKc1296 : Span terminate 1296 1320:=spanProof terminate 1296 24 (by decide +kernel)
theorem OysterDeck009OKc1320 : Span terminate 1320 1344:=spanProof terminate 1320 24 (by decide +kernel)
theorem OysterDeck009OKc1344 : Span terminate 1344 1368:=spanProof terminate 1344 24 (by decide +kernel)
theorem OysterDeck009OKc1368 : Span terminate 1368 1392:=spanProof terminate 1368 24 (by decide +kernel)
theorem OysterDeck009OKc1392 : Span terminate 1392 1416:=spanProof terminate 1392 24 (by decide +kernel)
theorem OysterDeck009OKc1416 : Span terminate 1416 1440:=spanProof terminate 1416 24 (by decide +kernel)
theorem OysterDeck009OK : Span terminate 1296 1440:=(spanJoin (spanJoin OysterDeck009OKc1296 (spanJoin OysterDeck009OKc1320 OysterDeck009OKc1344)) (spanJoin OysterDeck009OKc1368 (spanJoin OysterDeck009OKc1392 OysterDeck009OKc1416)))
end K3.Oyster
